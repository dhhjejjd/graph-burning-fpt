"""Boundary regressions; not a substitute for the proof."""

from band_reference import Z3, conjunction, disjunction, eq, exponent, geometry, mark_distances
from check_band40 import explicit_truth, require
from fast_band_reference import decide_fast, guard_choices, medium_radii, thresholds


def exact_parts():
    cases = 0
    for H in [set(),{0},{1,2,9},{0,1,2,3,4},set(range(18)),{100,101,102,103,104,105}]:
        for d in range(16*(len(H)+1),16*(len(H)+1)+12):
            A = medium_radii(d,H,d+1)
            require(len(A)==2+d%2,"number of radii")
            require(len(A)==len(set(A)) and not H.intersection(A),"disjointness")
            require(max(A)<d+1 and min(A)>=0 and sum(2*r+1 for r in A)==d,"exact weight")
            cases+=1
    print(f"{cases} independent 2/3-weight ownership checks")


def tiny_graphs():
    topologies = [(0,[]),(1,[]),(2,[]),(2,[(0,1,1)]),(1,[(0,0,3)]),
         (1,[(0,0,4),(0,0,3)]),(2,[(0,1,4),(0,1,1)]),
         (2,[(0,1,3),(0,1,3)]),(2,[(0,1,3),(1,1,3)]),
         (2,[(0,0,3),(1,1,3)])]
    count=0
    for h,E in topologies:
        for m in range(4):
            data={"marks":h,"budget":m,"edges":E}
            require(decide_fast(data)==explicit_truth(data),(data,"graph mismatch"))
            count+=1
    for m in (1,2,3):
        data={"marks":1,"budget":m,"edges":[(0,0,5)]}
        require(decide_fast(data,flat=True)==explicit_truth(data),("flat",data))
        count+=1
    print(f"{count} original-graph decision regressions")


def symbolic_mix():
    m=10**40
    X,Q,T=thresholds(4,1)
    middle0,middle1 = X+16,X+17
    tail=m*m-1-3-middle0-middle1
    require(m>=T and middle1<T<=tail,"intended three nonempty classes")
    names=["r0","d0","d1","d2","d3"]
    guards=next(guard_choices(m,1,((0,1),),(1,2),(3,),X,X,T))
    oracle=Z3()
    fix=[eq("r0",0),eq("d1",middle0),eq("d2",middle1)]
    require(oracle(names,guards+fix+[eq("d3",tail)]),"capacity equality")
    require(not oracle(names,guards+fix+[eq("d3",tail+1)]),"capacity +1")
    E=[(0,0,10**60),(0,0,10**60+5)]
    names,rows,menus=geometry(1,m,E,(0,1),mark_distances(1,E),[("mark",0)])
    X,_,T=thresholds(2,1)
    pack=next(guard_choices(m,1,(),(),(0,1),X,X,T))
    wrapped=[disjunction(conjunction(option) for option in menu) for menu in menus]
    require(len(names)==8 and oracle(names,rows+pack+wrapped),"giant model")
    print(f"three nonempty bands: exact capacity accepted and +1 rejected; giant graph uses {len(names)} variables")


def horizon_boundary():
    X,Q,T=thresholds(1,1)
    m0=T-1
    guards=next(guard_choices(m0,1,((0,3),),(),(),m0*m0,X,T))
    require(Z3()(["d0","r0"],guards+[eq("r0",0)]),"low horizon last value")
    guards=next(guard_choices(T,1,(),(0,),(),X,X,T))
    require(Z3()(["d0","r0"],guards+[eq("d0",T-1),eq("r0",0)]),"first high horizon")
    require(not Z3()(["d0","r0"],guards+[eq("d0",T),eq("r0",0)]),"medium upper strict")
    print("both sides of the horizon threshold and strict medium upper endpoint checked")


def hard_diagnostic():
    # Sample a single old recursive branch, never materialize the huge tree.
    p,Q=7,1
    n=exponent(p,Q)
    count_exponent=0
    for _ in range(p):
        x=1<<n
        d=(x//2)**2
        count_exponent+=n
        Q+=x//2
        next_n=exponent(p,Q)
        require(next_n>=n+2,"large-window threshold growth")
        n=next_n
    print("sample old-prefix threshold trajectory passed; accumulated log2 branching ≥",count_exponent)


if __name__=="__main__":
    exact_parts()
    tiny_graphs()
    symbolic_mix()
    horizon_boundary()
    hard_diagnostic()
