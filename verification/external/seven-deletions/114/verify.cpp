#include "core.hpp"
int main(int argc,char**argv) {
    assert(argc==2);
    load(argv[1]);
    const int n=int(cuts.size())-1;
    assert(n==(K-1)*r/2);
    const int bands=boundaries.size()-1;
    const int L=0,U=n;
    assert(L>=0 && L<U && U<=n);
    I cases=0,work=0,md=0,debt=0;
    atomic<int> progress(0);
    cerr<<"denominator "<<D<<" tilt bands "<<bands<<" x-cells "<<L<<" "<<U<<endl;
    #pragma omp parallel for schedule(dynamic,9) reduction(+:cases,work,debt) reduction(max:md)
    for(int l=L*n*bands;l<U*n*bands;l++){
        int a=l%(n*n)/n,b=l%n,k=bands-1-l/(n*n);
        I lb=threshold;nodes=0;fee=threshold;int depth=0;
        {
            bool ok=root(a,b,k,threshold,lb,depth);assert(ok);
        }
        int done=++progress;
        if(done%2000==0 || nodes>180000)fprintf(stderr,"completed %d / %d [%d %d %d @ %ld]\n",done,(U-L)*n*bands,a,b,k,nodes);
        cases++;md=max(md,I(depth));work+=nodes;
        assert(0<=fee && fee<=threshold);
        if(fee<threshold){
          #pragma omp critical
          cout<<"PAY "<<a<<" "<<b<<" "<<k<<" "<<threshold-fee<<" "<<XX<<" "<<YY<<" "<<TT<<endl;
          debt+=threshold-fee;
        }
    }
    assert(cases==bands*n*(U-L));
    cout<<(argc==2?"DONE ":"PARTIAL ")<<n<<" roots "<<cases<<" nodes "<<work<<" depth "<<md<<" target "<<threshold<<" loose "<<debt<<endl;
}
