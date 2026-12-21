#define FIVE_PARTITIONS
#include "screen.cpp"

// Y vanishes on both isolated letters, and separates the remaining triple.
static bool line_check(const Word &x,const Word &y,int p,int r){
    I d[3];int k=-1;
    for(int i=0;i<3;i++){
        d[i]=r*x.cnt[i]-p*y.cnt[i];
        if(d[i])k=i;
    }
    if(k<0)return false; // at most two discrepancies
    I u[3]{},v[3]{};
    int i=(k+1)%3,j=(k+2)%3;
    u[i]=d[k];u[k]=-d[i];v[j]=d[k];v[k]=-d[j];
    V base{};
    for(int t=1;t<=p/2;t++){
        V f{};
        for(int a=0;a<3;a++)for(int b=0;b<3;b++){
            I l=r*x.lag[t].a[a][b]-p*y.lag[t].a[a][b];
            f[0]+=l*u[a]*u[b];f[1]+=l*(u[a]*v[b]+v[a]*u[b]);f[2]+=l*v[a]*v[b];
        }
        if(f==V{})continue;
        if(base==V{}){base=f;continue;}
        V q=wedge(f,base);
        if(q!=V{}){
            if(q[0]*q[2]!=q[1]*q[1])return false;
            H s=q[0]?q[0]:0,t=q[0]?q[1]:1;
            for(int a=0;a<3;a++)for(int b=0;b<a;b++)
                if(s*(u[a]-u[b])+t*(v[a]-v[b])==0)return false;
            return true;
        }
    }
    if(base==V{})return true;
    H disc=base[1]*base[1]-4*base[0]*base[2];
    if(disc<0)return false;
    I s0=0,t0=0;
    for(int a=0;a<3;a++)for(int b=0;b<a;b++){
        I s=v[a]-v[b],t=u[b]-u[a];
        if(!s && !t)return false;
        if(base[0]*s*s+base[1]*s*t+base[2]*t*t==0){
            if(disc==0 || s0*t!=s*t0)return false;
            s0=s;t0=t;
        }
    }
    return true;
}

int main(int argc, char**argv) {
    if(argc!=3)return 2;
    int p=atoi(argv[1]),r=atoi(argv[2]);
    if(!(p<=L && p>r && r>p/2+1))return 2;
    int k;
    long long total=0,keep=0;
    while(cin>>k){
        vector<int> tmp(p+r),a(k);
        for(int &c:tmp){if(!(cin>>c) || c>=k || c<-2)return 3;}
        auto go=[&](auto &&rec,int j,int top)->void{
            if(k-j<3-top)return;
            if(j==k) {
                total++;
                string w;for(auto c:tmp)w.push_back('0'+(c<0?c+5:a[c]));
                Word x(w.substr(0,p)),y(w.substr(p));
                if(line_check(x,y,p,r) && survive(x,y,p,r)){keep++;cout<<x.s<<"\t"<<y.s<<"\n";}
                return;
            }
            for(int h=0;h<=top && h<3;h++){
                a[j]=h;rec(rec,j+1,max(top,h+1));
            }
        };
        go(go,0,0);
    }
    cerr<<p<<" "<<r<<" "<<total<<" "<<keep<<"\n";
}
