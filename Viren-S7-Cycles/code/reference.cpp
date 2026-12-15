// Cycle Mixing Project. Reconstruct the orbit scores independently of libfast.cpp.
// Compile as an ordinary command-line program. The verifier supplies the input.
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <stdexcept>

using word = std::uint64_t;
using integer = std::int64_t;

static word scramble(word x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static void scores(int n, unsigned int sample) {
    std::vector<int> u(n), v(n);
    const word key = scramble((word(n) << 32) + sample);
    for (int j=0; j<n; ++j) {
        const word value = scramble(key + word(j+1)*0x9e3779b97f4a7c15ULL);
        u[j] = int((value & 0xffffffffULL) % 6);
    }
    // Work modulo 6 throughout. Use primes in descending order.
    std::vector<int> steps;
    int m=n;
    for (int p=2; p<=m; ++p) {
        if (m%p) continue;
        steps.push_back(n/p);
        while (m%p==0) m/=p;
    }
    for (auto it=steps.rbegin(); it!=steps.rend(); ++it) {
        int prev=n-*it;
        for (int j=0; j<n; ++j) {
            const int dif=u[j]-u[prev];
            v[j]=dif<0 ? dif+6 : dif;
            if (++prev == n) prev=0;
        }
        v.swap(u);
    }
    constexpr int twice_real[] = {2,1,-1,-2,-1,1};
    constexpr int imag_unit[] = {0,1,1,0,-1,-1};
    std::vector<int> x(n), y(n);
    for (int j=0; j<n; ++j) {
        int k=(u[j]+u[(n-j)%n])%6;
        x[j]=twice_real[k];
        y[j]=imag_unit[k];
    }
    for (int d=1; d<n; ++d) {
        if (n%d) continue;
        // Sum from scratch in each residue class.
        integer energy=0;
        for (int r=0; r<d; ++r) {
            integer a=0, b=0;
            for (int j=r; j<n; j+=d) {
                a+=x[j];
                b+=y[j];
            }
            energy+=a*a+3*b*b;
        }
        if (energy%4) throw std::logic_error("invalid norm");
        std::cout << ' ' << energy/4-n;
    }
}
int main() {
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string line;
    while (std::getline(std::cin,line)) {
        std::istringstream row(line);
        int n;
        if (!(row>>n) || n<3 || n>65535) return 2;
        std::cout << n;
        unsigned int sample;
        while (row>>sample) scores(n,sample);
        if (!row.eof()) return 3;
        std::cout << '\n';
    }
    return std::cout.good()?0:4;
}
