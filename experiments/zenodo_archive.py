"""Read selected members of the public flagellar-motor dataset, without downloading the entire ZIP."""
import io, requests, zipfile, time

URL="https://zenodo.org/records/20088460/files/data%20(2).zip?download=1"
SIZE=34248442053


class Archive(io.RawIOBase):
    def __init__(self):
        self.session=requests.Session()
        self.at=0
        self.cache=[]
    def seekable(self):return True
    def tell(self):return self.at
    def seek(self,ofs,whence=0):
        self.at=(0,self.at,SIZE)[whence]+ofs
        if not 0<=self.at<=SIZE:raise ValueError('Invalid range')
        return self.at
    def read(self,n=-1):
        start=self.at
        end=SIZE if n<0 else min(SIZE,start+n)
        if end<=start:return b''
        for lo,hi,buf in self.cache:
            if lo<=start and end<=hi:
                self.at=end
                return buf[start-lo:end-lo]
        lo,hi=start,min(SIZE,max(end,start+32768))
        if lo>SIZE-250000:lo,hi=SIZE-250000,SIZE
        if hi-lo>50000000:raise ValueError('Unexpected response size')
        for i in range(3):
            try:
                with self.session.get(URL,headers={'Range':f'bytes={lo}-{hi-1}',
                         'Accept-Encoding':'identity'},stream=True,timeout=45) as response:
                    if response.status_code!=206 or response.headers.get('Content-Range')!=f'bytes {lo}-{hi-1}/{SIZE}':
                        raise ValueError((response.status_code,response.headers.get('Content-Range')))
                    data=response.content
                    if len(data)!=hi-lo:raise ValueError('Partial response')
                    self.cache.append((lo,hi,data))
                    self.at=end
                    return data[start-lo:end-lo]
            except requests.RequestException:
                if i==2:raise
                time.sleep(2+i*2)


if __name__=='__main__':
    with zipfile.ZipFile(Archive()) as z:
        for f in z.infolist():
            print(f.filename,f.file_size,f.compress_size,f.header_offset,sep='\t')
