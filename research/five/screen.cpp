// A necessary condition for a nonzero second-moment difference at rank three.
// Cyclic words with five letters in their union, up to simultaneous renaming,
// separate rotations, and simultaneous reflection (the latter only for the
// choice of the first representative). All rejection tests use integers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#include <cstdlib>

using namespace std;
using I = int64_t;
using H = __int128_t;
constexpr int L=18;
using V=array<H,3>;
struct Mat { I a[5][5]{}; };
struct Small { I a[3][3]{}; };
struct Word {
    string s;
    int mask=0;
    int cnt[5]{};
    Mat lag[L/2+1]{};
    explicit Word(const string &w):s(w){
        int n=s.size();
        for(int i=0;i<n;i++){
            int a=s[i]-'0';
            mask|=1<<a;
            cnt[a]++;
            for(int j=1;j<=L/2;j++) lag[j].a[a][s[(i+j)%n]-'0']++;
        }
    }
};
static bool representative(const string &w,int old,bool reflect) {
    int n=w.size();
    for(int dir:{1,-1}){
        if(dir<0 && !reflect) break;
        for(int t=dir==1?1:0;t<n;t++){
            int next=old, name[5]={-1,-1,-1,-1,-1},c=0;
            bool same=true;
            for(int j=0;j<n;j++){
                int k=w[(t+dir*j+n)%n]-'0';
                if(k!=w[j]-'0') same=false;
                if(k>=old){
                    if(name[k]<0) name[k]=next++;
                    k=name[k];
                }
                c=k-(w[j]-'0');
                if(c<0) return false;
                if(c>0) break;
            }
            if(dir==1 && same && !c) return false;
        }
    }
    return true;
}
static H det(const Small &m){
    auto &b=m.a;
    return H(b[0][0])*(H(b[1][1])*b[2][2]-H(b[1][2])*b[2][1])
          -H(b[0][1])*(H(b[1][0])*b[2][2]-H(b[1][2])*b[2][0])
          +H(b[0][2])*(H(b[1][0])*b[2][1]-H(b[1][1])*b[2][0]);
}
static V wedge(V x,V y){
    return {x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]};
}
static bool sameplane(V u,V v){ return wedge(u,v)==V{}; }
static V skew(const Small &m){
    auto &b=m.a;
    return {b[1][2]-b[2][1],b[2][0]-b[0][2],b[0][1]-b[1][0]};
}
static H bilinear(const Small &m,V u,V v){
    H t=0;
    for(int a=0;a<3;a++)for(int b=0;b<3;b++)t+=H(u[a])*v[b]*m.a[a][b];
    return t;
}
static bool survive(const Word &x,const Word &y,int p,int r){
    int g=gcd(p,r), P=p/g, R=r/g;
    I d[5];int k=-1,nz=0;
    for(int a=0;a<5;a++){
        d[a]=R*x.cnt[a]-P*y.cnt[a];
        if(d[a]){
            nz++;
            if(k==-1 || abs(d[a])<abs(d[k]))k=a;
        }
    }
    if(nz<4)return false;
    I common=0;
    for(auto z:d)common=gcd(common,z);
    for(auto &z:d)z/=common;
    // Gauge: set one coordinate to zero. Solve for coordinate k.
    int ids[3],t=0;
    for(int a=0;a<5 && t<3;a++) if(a!=k) ids[t++]=a;
    Small forms[L/2]{},mix{};
    V u{},v{};
    for(int j=1;j<=p/2;j++){
        auto get=[&](int a,int b)->I{return R*x.lag[j].a[a][b]-P*y.lag[j].a[a][b];};
        Small &f=forms[j-1];
        for(int a=0;a<3;a++)for(int b=0;b<3;b++){
            int i=ids[a],l=ids[b];
            f.a[a][b]=d[k]*d[k]*get(i,l)-d[i]*d[k]*get(k,l)
                         -d[k]*d[l]*get(i,k)+d[i]*d[l]*get(k,k);
        }
        if(det(f)!=0)return false;
        V z=skew(f);
        if(z!=V{}){
            if(u==V{})u=z;
            else if(v==V{} && !sameplane(z,u))v=z;
        }
        // The skew kernel is contained in any common totally null plane.
        if(bilinear(f,u,u)!=0)return false;
        for(int a=0;a<3;a++)for(int b=0;b<3;b++)
            mix.a[a][b]+=j*f.a[a][b]+(j%3-1)*f.a[b][a];
        if(det(mix)!=0)return false;
    }
    for(int j=0;j<p/2;j++){
        const Small &f=forms[j];
        if(bilinear(f,u,u) || bilinear(f,v,v) ||
           bilinear(f,u,v) || bilinear(f,v,u))return false;
    }
    // The forced skew line cannot have a proper period on either list.
    if(p>=16 && u!=V{}){
        H A[5]{};
        for(int j=0;j<3;j++){
            A[ids[j]]=d[k]*u[j]; A[k]-=d[ids[j]]*u[j];
        }
        for(const auto *row:{&x,&y}){
            int n=row->s.size();
            for(int h=1;h<=n/2;h++) if(n%h==0){
                bool equal=true;
                for(int j=h;j<n;j++) if(A[row->s[j]-'0']!=A[row->s[j-h]-'0']){equal=false;break;}
                if(equal)return false;
            }
        }
    }
    // Independent required lines must distinguish every letter.
    if(p>=15 && v!=V{}){
        H a[5]{},b[5]{};
        for(int t=0;t<3;t++){
            a[ids[t]]=H(d[k])*u[t]; a[k]-=H(d[ids[t]])*u[t];
            b[ids[t]]=H(d[k])*v[t]; b[k]-=H(d[ids[t]])*v[t];
        }
        for(int i=0;i<5;i++)for(int j=0;j<i;j++)
            if(a[i]==a[j] && b[i]==b[j])return false;
    }
    return true;
}

#include <thread>
#include <atomic>
#include <mutex>
#include <sstream>
#include <type_traits>
// Each lane computes a 5-by-5 determinant in Z/(65536). This is an
// optional, one-way rejection test. A nonzero residue certifies a nonzero
// integer determinant. Only zero residues pass on to the exact screen.
using Lane = uint16_t __attribute__((vector_size(16)));
struct alignas(16) Batch { Lane a[25]; };
static inline Lane minor4(const Lane *u,const Lane *v,const Lane *w,const Lane *z,
                          int i,int j,int k,int l) {
    return (u[i]*v[j]-u[j]*v[i])*(w[k]*z[l]-w[l]*z[k])
          -(u[i]*v[k]-u[k]*v[i])*(w[j]*z[l]-w[l]*z[j])
          +(u[i]*v[l]-u[l]*v[i])*(w[j]*z[k]-w[k]*z[j])
          +(u[j]*v[k]-u[k]*v[j])*(w[i]*z[l]-w[l]*z[i])
          -(u[j]*v[l]-u[l]*v[j])*(w[i]*z[k]-w[k]*z[i])
          +(u[k]*v[l]-u[l]*v[k])*(w[i]*z[j]-w[j]*z[i]);
}
static inline Lane det5(const Batch &p,const Batch &r){
    Lane a[25];
    for(int i=0;i<25;i++) a[i]=p.a[i]-r.a[i];
    auto u=a+5,v=a+10,w=a+15,z=a+20;
    return a[0]*minor4(u,v,w,z,1,2,3,4)-a[1]*minor4(u,v,w,z,0,2,3,4)
          +a[2]*minor4(u,v,w,z,0,1,3,4)-a[3]*minor4(u,v,w,z,0,1,2,4)
          +a[4]*minor4(u,v,w,z,0,1,2,3);
}
struct Packed {
    char letters[L]{};
    uint16_t h[25]{};
    Packed(const string &s,int m,int mult) {
        copy(s.begin(),s.end(),letters);
        int n=s.size();
        const int weight[]={0,1,7,37,103,613,2039,5653,16477,37727};
        for(int i=0;i<n;i++)for(int j=1;j<=m;j++)
            h[5*(s[i]-'0')+(s[(i+j)%n]-'0')]+=weight[j]*mult;
    }
    Word unpack(int n) const {return Word(string(letters,letters+n));}
};
static vector<Packed> packed_words(int n,int old,int want,int m,int mult,bool star,bool first){
    vector<Packed> answer;
    auto rec=[&](auto &&again,string &w,int top,int mask)->void{
        if(n-int(w.size())<want-top)return;
        if(int(w.size())==n){
            // For p=14 the proof reduces the first word to four letters,
            // each confined to one parity.
            if(!star && n==14) {
                int used[2]{};
                for(int i=0;i<n;i++)used[i%2]|=1<<(w[i]-'0');
                if(used[0]&used[1])return;
            }
            if(star && w.back()!='0' && w.front()!='0')return;
            if(top==want && __builtin_popcount(mask)>=3 && representative(w,old,first))
                answer.emplace_back(w,m,mult);
            return;
        }
        for(int a=0;a<min(want,top+1);a++){
            // From length 15, zero is the common center of the star.
            if(star && a && (w.empty() || w.back()!='0'))continue;
            w.push_back(char('0'+a));
            again(again,w,max(top,a+1),mask|(1<<a));
            w.pop_back();
        }
    };
    string w;rec(rec,w,old,0);return answer;
}
#ifndef FIVE_PARTITIONS
int main(int argc,char **argv){
    if(argc<4 || argc>5){cerr<<"usage: screen p r output.tsv [threads]\n";return 2;}
    int p=atoi(argv[1]),r=atoi(argv[2]),nt=argc==5?atoi(argv[4]):4;
    if(p>15 && !((p==16 || p==18) && (r==10 || r==12 || r==14 || r==15 || r==16)))return 2;
    if(!(p<=L && p>r && r>p/2+1 && 1<=nt && nt<=10))return 2;
    if (p==14 && !(r==9 || r==10 || r==12))return 2;
    bool star=p>=15;
    if(p==15 && !(r==9 || r==10 || r==12 || r==14))return 2;
    ofstream file(argv[3]); if(!file)return 3;
    I total=0;vector<string> todo;mutex lock;
    for(int a=3;a<=5;a++){
        if(p==14 && a!=4)continue;
        auto left=packed_words(p,star?1:0,a,p/2,r/gcd(p,r),star,true);
        auto right=packed_words(r,a,5,p/2,p/gcd(p,r),star,false);
        total+=I(left.size())*right.size();
        cerr<<p<<","<<r<<" labels="<<a<<" left="<<left.size()<<" right="<<right.size()<<endl;
        const int nr=right.size(),nl=left.size();
        vector<Batch> packs((nr+7)/8);
        for(int j=0;j<nr;j++)for(int t=0;t<25;t++)packs[j/8].a[t][j%8]=right[j].h[t];
        vector<thread> workers;
        atomic<int> next{0};
        for(int w=0;w<nt;w++)workers.emplace_back([&](){
            vector<string> results;
            const int size=128;
            int start;
            while((start=next.fetch_add(size))<nl){
                Batch xs[size];
                int last=min(start+size,nl);
                for(int i=start;i<last;i++)for(int t=0;t<25;t++)
                    for(int j=0;j<8;j++)xs[i-start].a[t][j]=left[i].h[t];
                for(int block=0;block<int(packs.size());block+=192){
                    for(int i=start;i<last;i++){
                        for(int j=block;j<min(int(packs.size()),block+192);j++){
                            Lane z=det5(xs[i-start],packs[j]);
                            if(__builtin_expect((z[0] && z[1] && z[2] && z[3] && z[4] && z[5] && z[6] && z[7]),1))continue;
                            for(int k=0;k<8 && j*8+k<nr;k++)if(!z[k]){
                                auto x=left[i].unpack(p), y=right[j*8+k].unpack(r);
                                if(survive(x,y,p,r))results.push_back(x.s+"\t"+y.s+"\n");
                            }
                        }
                    }
                }
            }
            lock_guard<mutex> guard(lock);
            todo.insert(todo.end(),results.begin(),results.end());
        });
        for(auto &th:workers)th.join();
    }
    sort(todo.begin(),todo.end());
    for(auto &s:todo)file<<s;
    cout<<p<<'\t'<<r<<'\t'<<total<<'\t'<<todo.size()<<'\n';
    return file?0:3;
}
#endif
