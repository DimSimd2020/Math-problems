// P16: exact exhaustion of line-all-even subsets of {0,1,2}^3.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using U = uint32_t;
using Vec = std::array<int,3>;
struct Projection { Vec dir; U singles=0; std::vector<U> nonsingles; };
int main() {
  std::vector<Vec> p;
  for(int x=0;x<3;++x) for(int y=0;y<3;++y) for(int z=0;z<3;++z) p.push_back({x,y,z});
  std::set<Vec> dirs;
  for(int x=0;x<=2;++x) for(int y=-2;y<=2;++y) for(int z=-2;z<=2;++z) {
    if(x==0 && (y<0 || (y==0 && z<=0))) continue;
    if(std::gcd(std::gcd(x,y),z)==1) dirs.insert({x,y,z});
  }
  std::vector<Projection> proj;
  for(auto d:dirs) {
    std::map<Vec,U> fibers;
    for(unsigned i=0;i<p.size();++i) {
      auto a=p[i];
      fibers[{a[1]*d[2]-a[2]*d[1],a[2]*d[0]-a[0]*d[2],a[0]*d[1]-a[1]*d[0]}] |= U(1)<<i;
    }
    Projection q{d,0,{}};
    for(auto [unused,b]:fibers) if((b&(b-1))==0) q.singles|=b; else q.nonsingles.push_back(b);
    proj.push_back(q);
  }
  std::stable_sort(proj.begin(),proj.end(),[](auto const& a,auto const& b){return a.nonsingles.size()<b.nonsingles.size();});
  // Generic directions yield the cardinality, so examine every even subset.
  std::vector<uint64_t> passed(proj.size());
  uint64_t survivors=0;
  for(U i=0; i<(U(1)<<26); ++i) {
    U m=(i<<1)|(__builtin_popcount(i)&1);
    bool ok=true;
    for(unsigned j=0;j<proj.size();++j) {
      auto const& q=proj[j];
      unsigned odd=__builtin_popcount(m&q.singles)&1;
      for(U f:q.nonsingles) odd^=(m&f)!=0;
      if(odd){ok=false;break;} ++passed[j];
    }
    if(ok){ ++survivors; std::cout<<"survivor mask = "<<m<<'\n'; }
  }
  std::cout<<"directions = "<<proj.size()<<"; even subsets = "<<(U(1)<<26)<<"; survivors = "<<survivors<<'\n';
  for(unsigned j=0;j<proj.size();++j) {
    auto d=proj[j].dir;
    std::cout<<j+1<<": ("<<d[0]<<","<<d[1]<<","<<d[2]<<") "<<passed[j]<<'\n';
  }
  return survivors==1 ? 0 : 1;
}