premises26([
    [neg(q), h],
    [neg(p), h],
    [neg(r), q],
    [neg(h), r],
    [neg(h)]
]).

negated_goal26([q, p]).

opposite(neg(A), A).
opposite(A, neg(A)) :- atom(A).

refute(Clauses, []) :-
    member([], Clauses), !.
refute(Clauses, [step([L], Other, New) | Rest]) :-
    member([L], Clauses),
    opposite(L, Opposite),
    member(Other, Clauses),
    select(Opposite, Other, New),
    \+ member(New, Clauses), !,
    refute([New | Clauses], Rest).

proof26(Steps) :-
    premises26(Premises),
    negated_goal26(NegatedGoal),
    append(Premises, [NegatedGoal], Clauses),
    refute(Clauses, Steps).

print_steps([]).
print_steps([step(Unit, Other, New) | Rest]) :-
    write(Unit), write(' + '), write(Other), write(' => '), write(New), nl,
    print_steps(Rest).

unification26 :-
    First = q(f(a), g(_X)),
    Second = q(Y, Y, f(a)),
    First = Second.

main :-
    write('1. Resolution proof of (~q /\\ ~p)'), nl,
    write('Add the negated goal: q \\/ p, represented by [q,p].'), nl,
    proof26(Steps),
    print_steps(Steps),
    write('Empty clause []. Goal proved.'), nl, nl,
    write('2. Unify q(f(a), g(X)) with q(Y, Y, f(a))'), nl,
    ( unification26 ->
        write('true')
    ;   write('false. Different arities (2 and 3).')
    ), nl.

:- initialization(main).
