AttachSpec("spec"); // Necessary: https://github.com/edgarcosta/MagmaPolred
SetNthreads(4);
load "TowerFieldAlgorithm.m";
load "FrobeniusPrimeSets.m";

// Algorithm parameters for the 3-adic example
q := 3;
PolyQ<x> := PolynomialRing(Rationals());
K<a> := NumberField(x^2 - x + 1);
S := [3];
P := NFirstPrimes(20);
Exclude(~P, 3);
f := 3;

// The first iteration constructs K1 from the base field.
L := K;
middleExtensions := [* K *];
while true do
    print "";
    print "*******************************************************";
    print "";
    print "++++";
    print "Current Base Field:", L;
    print "++++";
    t0 := Realtime(); 
    L := nextStep_rel(K, L, S, P, f : q := q);
    print "++++";
    print "Current step took", Realtime(t0), "seconds.";
    print "++++";
    print L;
    print "++++";
    if Type(L) eq Type(-1) then
        print "We found K_S = K_{i-1}.";
        break;
    end if;
    print "Computing Optimized Representation...";
    L:=OptimizedRepresentation2(L);

    print L;
    print "++++";
    Append(~middleExtensions, L);


    if Degree(L) eq 54 then
        print "Found last layer. With Theorem 8.1 we can conclude.";
        break;
    end if;
end while;

// Compare primes over the quadratic base using the last field saved by the tower.
Llast := middleExtensions[#middleExtensions];
error if not IsSubfield(K, Llast), "The last tower field must contain the quadratic base.";
Lrel := RelativeField(K, Llast);
Sbase := &join[{v[1] : v in Factorization(p*Integers(K))} : p in S];

// In dimension two, T also suffices for traces when the determinants agree.
T, Tprime := FrobeniusPrimeSets(Lrel, Sbase, 2 : UseResolvents := true);
print "T =", T;
print "T' (without assuming equal determinants) =", Tprime;
