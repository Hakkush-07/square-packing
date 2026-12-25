// Short diagnostic replay of the cells flagged by the recorded sweeps.
// This uses the same checker as the full proof and covers only the list.
#define main full_replay
#include "verify.cpp"
#undef main
int main(int argc,char **argv){
 if(argc!=2){cerr<<"Usage: ./recheck 17|18"<<endl;return 2;}
 string dir=argv[1];assert(dir=="17"||dir=="18");
 load((dir+"/cover.txt").c_str());
 bonuses((dir+"/credits.txt").c_str());
 assert(to_string(K)==dir);
 ifstream f(dir+"/exceptions.txt");
 int i,j,k,n=0;I nodes=0;
 bool seen[170][170][5]={};
 while(f>>i){
    assert(f>>j>>k);
    assert(i>=0&&i<cells&&j>=0&&j<cells&&k>=0&&k<5);
    assert(!seen[i][j][k]);seen[i][j][k]=true;
    Work w;w.goal=max<I>(0,target-credit[i][j]);
    assert(w.goal<target);
    if(!root(i,j,k,w)){
       cerr<<"Unresolved "<<i<<" "<<j<<" "<<k<<endl;return 1;
    }
    nodes+=w.count;n++;
 }
 assert(f.eof()&&n==(K==18?5:46));
 cout<<"Side "<<K<<", "<<n<<" selected boxes, "<<nodes<<" nodes, 0 unresolved"<<endl;
 return 0;
}
