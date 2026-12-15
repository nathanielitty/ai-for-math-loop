#define ATSP_TEST
#include "../src/main.cpp"
// Test all 3^12 loopless labeled 4-city inputs in process. The independent
// oracle tries every permutation on the original signed costs.
int main(){
    int feasible=0;
    uint64_t pooled_bits=0;
    for(int id=0;id<531441;++id){
        int z=id;
        Input a; a.n=4; a.cost.resize(16); a.original.resize(16);
        a.digits=4;
        for(int i=0;i<4;i++) for(int j=0;j<4;++j) if(i!=j){
            int t=z%3; z/=3;
            if(t){
                a.row[i]|=bit(j);
                a.original[i*4+j]=t==1?-2:7;
                a.cost[i*4+j]=t==1?0:9;
            }
        }
        Tour perm{0,1,2,3};
        int best=100;
        do{
            int sum=0;
            for(int i=0;i<4;++i){
                int x=perm[i],y=perm[(i+1)%4];
                if(!(a.row[x]&bit(y))){sum=200;break;}
                sum+=a.original[4*x+y].get_num().get_si();
            }
            best=min(best,sum);
        }while(next_permutation(perm.begin()+1,perm.end()));
        feasible+=(best<100);
        for(auto mode:{"tensor","enumerate","pool3","pool4","hk","stoian","memo"}){
            Stats st; auto tour=run<int>(a,mode,st); pooled_bits+=st.pool_steps;
            if((best==100)!=tour.empty() || (!tour.empty() && a.verify(tour)!=best)){
                cerr<<"Mismatch "<<mode<<" at "<<id<<"\n"; return 1;
            }
        }
    }
    cout<<"Passed 531441 inputs x 7 solvers, "<<feasible<<" feasible, "<<pooled_bits<<" pooled bits\n";
}
