// Access the continuous checker for fixed centers and narrow slope brackets.
#define main full_replay
#include "verify.cpp"
#undef main
int main(){
 load("cover.txt");
 I x,y,a,b;
 while(cin>>x>>y>>a>>b){
    assert(x>=H&&y>=H&&x<=N*E/2&&y<=N*E/2);
    Slope p(a,b);
    Dir r,s;
    Band X={{x,0},{x,0}},Y={{y,0},{y,0}};
    r.init(p,X,Y);s.init(p,Y,{flip(X.a),flip(X.a)});
    Sum sum;
    scan(p,r,sum,false);scan(p,s,sum,true);
    cout<<sum.lower(target)<<'\n';
 }
}
