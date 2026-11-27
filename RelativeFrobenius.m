load "RelativeFrobeniusResolvents.m";

/*
 * Arithmetic Frobenius in a finite Galois extension L/K of number fields.
 * Present L as an extension of K, with K its coefficient field.
 */
function relativePrimeIsValid(OK, p)
    return ISA(Type(p), RngOrdIdl) and Order(p) cmpeq OK and
        not IsZero(p) and IsPrime(p);
end function;

function relativeFrobeniusBaseOrder(L)
    error if not ISA(Type(L), FldNum) or IsAbsoluteField(L),
        "Expected a number field presented as a relative extension L/K.";
    return Integers(BaseField(L));
end function;

// Prepare the group, orders and an integral primitive element's conjugates once.
function relativeFrobeniusContext(L)
    OK := relativeFrobeniusBaseOrder(L);
    G, _, action := AutomorphismGroup(L);
    error if #G ne Degree(L), "L must be Galois over its base field.";
    OL := Integers(L);

    theta := PrimitiveElement(L);
    integral, alpha := IsCoercible(OL, theta);
    if not integral then
        d := LCM([Denominator(c) : c in Coefficients(AbsoluteMinimalPolynomial(theta))]);
        alpha := OL!(d * theta);
    end if;
    automorphisms := [* *];
    for g in G do
        sigma := action(g);
        Append(~automorphisms, <g, Order(g), sigma, OL!sigma(L!alpha)>);
    end for;
    return <G, OK, OL, action, alpha, automorphisms>;
end function;

// For a validated base prime p, return Frobenius at P above p, or false,P if ramified.
function relativeFrobeniusAtPrime(C, p)
    G, OK, OL, action, alpha, automorphisms := Explode(C);
    factors := Decomposition(OL, p);
    P, e := Explode(factors[1]);
    if e gt 1 then return false, P; end if;

    f := #G div #factors;
    if f eq 1 then return Identity(G), P; end if;
    F, reduce := ResidueClassField(P);
    q := AbsoluteNorm(p);
    target := reduce(alpha)^q;
    // The Frobenius has order f and satisfies this congruence on any integral
    // alpha. A unique match suffices even when alpha does not generate O_L.
    possible := [* a : a in automorphisms | a[2] eq f and reduce(a[4]) eq target *];
    if #possible eq 1 then return possible[1][1], P; end if;

    // At index primes several conjugates can have the same reduction.
    // Test membership in D(P) and the q-power action on a generator of k(P).
    gen := Generator(F, PrimeField(F));
    L := NumberField(OL);
    lift := L!(gen @@ reduce);
    generators := [L!z : z in Generators(P)];
    wanted := gen^q;
    matches := [G | ];
    for a in possible do
        sigma := a[3];
        if reduce(OL!sigma(lift)) eq wanted and
                forall{z : z in generators | OL!sigma(z) in P} then
            Append(~matches, a[1]);
        end if;
    end for;
    error if #matches ne 1, "Could not identify a unique relative Frobenius.";
    return matches[1], P;
end function;

/*
 * L is a relative Galois extension of number fields, p an unramified prime
 * ideal of the maximal order of its base field. Return g, P and action, where
 * P lies over p and action(g) induces x -> x^AbsoluteNorm(p) modulo P.
 * A different prime above p gives a conjugate element.
 */
function RelativeFrobeniusElement(L, p)
    error if not relativePrimeIsValid(relativeFrobeniusBaseOrder(L), p),
        "Expected a nonzero prime ideal of the maximal order of the base field.";
    C := relativeFrobeniusContext(L);
    g, P := relativeFrobeniusAtPrime(C, p);
    error if g cmpeq false, "Relative Frobenius requires an unramified prime.";
    return g, P, C[4];
end function;

// Share field data across a prime search. A ramified prime returns false so
// that the search can skip it. A failed resolvent test can still be unramified.
function relativeFrobeniusClassEvaluator(C, useResolvents)
    if not useResolvents then
        return func<p | relativeFrobeniusAtPrime(C,p)>;
    end if;
    resolvents := prepareRelativeFrobeniusResolvents(C);
    function evaluate(p)
        g := relativeResolventClass(resolvents,p);
        if g cmpne false then return g; end if;
        g, _ := relativeFrobeniusAtPrime(C,p);
        return g;
    end function;
    return evaluate;
end function;

/*
 * For repeated queries in L/K, F, action := RelativeFrobeniusClassMap(L)
 * prepares the group once. For an unramified base prime p, F(p) represents
 * its arithmetic Frobenius class and action(F(p)) acts on L.
 * UseResolvents precomputes the Dokchitser class resolvents. To also obtain
 * the specific upstairs prime for an element, use RelativeFrobeniusElement.
 */
function RelativeFrobeniusClassMap(L : UseResolvents := false)
    error if Type(UseResolvents) ne BoolElt, "UseResolvents must be boolean.";
    C := relativeFrobeniusContext(L);
    evaluate := relativeFrobeniusClassEvaluator(C,UseResolvents);
    function representative(p)
        error if not relativePrimeIsValid(C[2],p),
            "Expected a nonzero prime ideal of the maximal order of the base field.";
        g := evaluate(p);
        error if g cmpeq false, "Relative Frobenius requires an unramified prime.";
        return g;
    end function;
    return representative, C[4];
end function;
