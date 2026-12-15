// Integer phase samples for the cyclic walk. No floating point or FFT.
#include <algorithm>
#include <cstdint>
#include <vector>
using i64 = std::int64_t;
using u64 = std::uint64_t;
using std::vector;
namespace {
inline u64 mix(u64 x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}
struct Pair {int a,b;};
constexpr Pair unit[6] = {{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};
inline void difference(int n,int shift,int *w,int *v){
    int i=0;
    for(;i<shift;i++) v[i]=w[i]-w[i+n-shift];
    for(;i<n;i++) v[i]=w[i]-w[i-shift];
}
}
// Matrix with rows indexed by samples and columns by increasing proper divisor.
extern "C" void orbit_matrix(int n, int k, const std::uint32_t *samples, i64 *out) {
    vector<int> divs, primes;
    for (int d=1;d<=n;d++) if(n%d==0) divs.push_back(d);
    int m=n;
    for (int p=2;p<=m;p++) if (m%p==0){
        primes.push_back(p); do m/=p; while(m%p==0);
    }
    const int t=int(divs.size())-1;
    vector<int> parent(t),offset(t+1);
    for(int i=0;i<t;i++){
        int j=i+1;
        while(divs[j]%divs[i]) j++;
        parent[i]=j;
        offset[i+1]=offset[i]+divs[i];
    }
    vector<Pair> buf(offset[t]+n);
    vector<int> w(n),v(n);
    for(int a=0;a<k;a++) {
        const u64 seed=(u64(n)<<32) ^ u64(samples[a]);
        u64 s=mix(seed);
        for(int j=0;j<n;j++){
            s+=UINT64_C(0x9e3779b97f4a7c15);
            w[j]=int(std::uint32_t(mix(s))%6);
        }
        for(int p:primes) {
            difference(n,n/p,w.data(),v.data());
            w.swap(v);
        }
        Pair *y=buf.data()+offset[t];
        // A constant multiple of 6 avoids sign-sensitive remainders.
        for(int j=0;j<=n/2;j++){
            int k2=j==0?0:n-j;
            int q=(w[j]+w[k2]+6144)%6;
            y[j]=y[k2]=unit[q];
        }
        for(int i=t-1;i>=0;i--){
            int d=divs[i], len=divs[parent[i]];
            const Pair *src=buf.data()+offset[parent[i]];
            Pair *dst=buf.data()+offset[i];
            for(int j=0;j<d;j++) dst[j]={src[j].a+src[j+d].a,src[j].b+src[j+d].b};
            for(int h=2*d;h<len;h+=d) {
                for(int j=0;j<d;j++){
                    dst[j].a+=src[j+h].a;
                    dst[j].b+=src[j+h].b;
                }
            }
            i64 score=-n;
            for(int j=0;j<d;j++){
                i64 x=dst[j].a, z=dst[j].b;
                score+=x*x+x*z+z*z;
            }
            out[a*t+i]=score;
        }
    }
}
