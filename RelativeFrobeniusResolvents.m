/*
 * Relative form of Dokchitser--Dokchitser, Identifying Frobenius elements
 * in Galois groups, Theorem 5.3 (https://arxiv.org/abs/1009.5388).
 * C = <G, O_K, O_L, action, ...> describes an explicitly Galois field L/K.
 * Construct the class resolvents once, using exact arithmetic in L.
 */
function prepareRelativeFrobeniusResolvents(C)
    G := C[1];
    OK := C[2];
    K := NumberField(OK);
    L := NumberField(C[3]);
    automorphisms := C[6];
    theta := L!C[5];
    f := MinimalPolynomial(theta,K);
    assert Degree(f) eq #G;
    roots := [L!a[4] : a in automorphisms];
    R<X> := PolynomialRing(K);
    representatives := [c[3] : c in ConjugacyClasses(G)];
    elements := [a[1] : a in automorphisms];
    index := AssociativeArray(G);
    for i in [1..#elements] do index[elements[i]] := i; end for;
    // Magma acts on the right: applying g to the t-th root gives root t*g.
    permutations := [[index[t*g] : t in elements] : g in representatives];

    // First try a small h. For the subsequent choices h(a) = f(j)/(j-a)
    // at every root a. Distinct permutations give distinct rational functions
    // sum_a g(a)/(j-a) of j, so only finitely many integers j can collide.
    h := X^2;
    j := 0;
    while true do
        values := [Evaluate(h,a) : a in roots];
        resolvents := [];
        for perm in permutations do
            s := &+[values[i]*roots[perm[i]] : i in [1..#roots]];
            // The conjugates of s are precisely the values for this class.
            Append(~resolvents,MinimalPolynomial(s,K));
        end for;
        if #Seqset(resolvents) eq #representatives then break; end if;
        while Evaluate(f,j) eq 0 do j +:= 1; end while;
        h := ExactQuotient(f-Evaluate(f,j),X-j);
        j +:= 1;
    end while;

    coefficients := func<b | [OK!c : c in Coefficients(b)]>;
    return <OK, coefficients(f), coefficients(h), representatives,
            [coefficients(b) : b in resolvents]>;
end function;

/*
 * Return a representative of the arithmetic Frobenius class of the base
 * ideal p, or false if f has bad reduction or this trace test is ambiguous.
 * A defining-polynomial index prime or a resolvent collision can be unramified;
 * callers can still identify its Frobenius using a prime of O_L above p.
 */
function relativeResolventClass(R,p)
    error if Order(p) cmpne R[1], "The prime must belong to the base order used for the resolvents.";
    k,red := ResidueClassField(p);
    P := PolynomialRing(k);
    reduce := func<b | P![red(a) : a in b]>;
    f := reduce(R[2]);
    if not IsSeparable(f) then return false; end if;
    A<x> := quo<P | f>;
    // Lagrange interpolation: the trace of u in k[X]/f is the coefficient
    // of X^(deg(f)-1) in f' * u modulo f, for monic separable f.
    u := Evaluate(reduce(R[3]),x) * x^(#k);
    s := Coefficient((A!Derivative(f))*u,Degree(f)-1);
    matches := [i : i in [1..#R[4]] | Evaluate(reduce(R[5][i]),s) eq 0];
    if #matches ne 1 then return false; end if;
    return R[4][matches[1]];
end function;
