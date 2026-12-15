# When is it safe to rule out a tour?

**The cheapest tour so far can lose.** The algorithm reads the edge prices one binary digit at a time. The proof explains how far behind a tour can fall before it becomes safe to forget it.

Lean is a program that checks the logical steps in a mathematical argument. You can follow this one with addition and doubling. I’ll start with two tours, then show you where the claims appear in the proof.

## 1. Watch the winner change

In [this three-city graph](examples/flip3.txt), start at city 0, visit the other two cities once, and return home. There are only two choices. The cost of an edge can depend on which way you travel.

| Tour | Edge prices in binary | First digit only | Both digits |
|:--|:--|:--|:--|
| A · 0 → 1 → 2 → 0 | 01, 01, 01 | 0 + 0 + 0 = **0** | 1 + 1 + 1 = **3** |
| B · 0 → 2 → 1 → 0 | 10, 00, 00 | 1 + 0 + 0 = **1** | 2 + 0 + 0 = **2** |

A leads after the first digit. If we kept only A, we’d pay 3. B stays in contention and wins at 2.

<!-- FLIP -->

Every new digit **doubles the old total, then adds one for each edge whose new digit is 1**. A gains three ones. B gains none. This is the whole cost update in Lean, called `nextCost`.

## 2. When can we safely drop a tour?

On a tour of *n* cities there are *n* edges, counting the trip home. A single new digit adds between zero and *n* ones.

Imagine six cities. A particular tour is 7 behind the current leader. Even if the leader picks up all six ones and the trailing tour picks up none, the gap becomes at least **2 × 7 − 6 = 8**. The leader may change, which could put the trailing tour even further behind.

The same reasoning works at every later digit. A gap greater than *n* stays greater than *n*. The algorithm keeps every tour within *n* of the leader, including ties and the boundary. Lean calls this set `Active` and proves the gap argument in `outsideLoses`. Keeping a tour means the algorithm can still recover it. It needn’t keep a separate record for each tour.

## 3. Why would a pool contain a costly tour?

A **pool** records how many times each directed edge is used across several tours. Imagine erasing the tour names from two sets of tickets. The ticket counts can be enough to put the journeys back together in more than one way.

In [the six-city example](examples/six-switches.txt), leave 0, visit 1 and 2 in either order, then reach 3. Visit 4 and 5 in either order and return to 0. Only two tickets cost money. Going from 0 to 1 costs 4. Going from 3 to 4 costs 5. All other allowed edges are free.

| First leg to 3 | Second leg home | Tour price |
|:--|:--|--:|
| 0 → 2 → 1 → 3 | 3 → 5 → 4 → 0 | 0 |
| 0 → 1 → 2 → 3 | 3 → 5 → 4 → 0 | 4 |
| 0 → 2 → 1 → 3 | 3 → 4 → 5 → 0 | 5 |
| 0 → 1 → 2 → 3 | 3 → 4 → 5 → 0 | 9 |

Take the tours costing 4 and 5. At city 3, swap their second legs. You now have the tours costing 9 and 0. **Every edge count is unchanged.** The pool covers all four tours even if we built it from just two.

<!-- SWAP -->

Here the minimum is 0. The six-point window includes 0, 4 and 5. The 9 is outside. Would finding it in the same pool break the proof?

No. The rule for a two-tour pool allows **total** excess of at most 2 × 6 = 12. The total is 9 in either pairing. No tour can contribute negative excess, since the minimum is a lower bound. So even in a pairing we haven’t seen, no single tour can be more than 12 above the minimum. This is `coveredBound`. The algorithm separately checks which tours qualify for the next round.

### Why the remainder test gives an exact answer

For any two-tour pool meeting that rule on six cities, the next cost above twice the old minimum can be at most **2 × 12 + 6 = 30**. The solver asks for the remainder after dividing by 31. The only possible answers range from 0 to 30, so none can wrap around and impersonate a smaller value. Lean calls this `exactOffset`. The calculation illustrates the general rule for a two-tour pool. The four-tour version uses a larger divisor.

The old winner itself gives an answer between 0 and 6. Any tour outside the old window is already too far behind. So the first successful check from 0 through 6 finds the new minimum. That’s `firstIsOptimal`.

### Why the argument keeps working

We need two promises at the beginning of each round. Every contender must be recoverable from some pool. Each pool’s total excess must stay within its budget. The first promise stops us losing the winner. The second keeps the remainder test honest.

Before we read any digits, every tour costs zero. We can group all the tours and both promises hold. After a digit, the proof above tells us the new minimum. We can now check which tours are still within *n* of it, including tours found by rearranging the tickets.

In the four-tour construction, we pair eligible tours inside each old pool, then pair the resulting totals across pools. If a single item is left over, we can use it twice. Each contender still has a way to appear in a group. Each new group has a way to split into four eligible tours, so its total excess is at most 4 × *n*. Any other split has the same total price.

That restores both promises. Lean repeats this argument for however many digits the prices have. Mathematicians call this **induction**. It explains why the number of rounds doesn’t weaken the guarantee. How quickly we can find those groups is a separate question.

## 4. How does the solver know it found one trip?

Requiring one arrival and one departure at every city could accept two separate round trips, say 0 → 1 → 0 and 2 → 3 → 2. The counting method cancels them.

Keep the cycle through 0 unmarked. Each other cycle can be left alone or marked, and each marked cycle flips the sign of the count. In the example the two choices contribute +1 and −1, giving zero. Whenever there’s an extra cycle, toggling its mark pairs every contribution with its opposite. A single round trip through every city has just one choice and contributes +1.

The Python reference uses this count to ask whether any tour satisfies the current conditions. It can also ask whether a particular edge can be included, then fix that edge and ask again. These questions recover a route. The cancellation calculation above explains the reference code. The Lean cost proof assumes the answers to these questions are correct.

## 5. What did we add to Lean?

The faster C++ experiment shares work between partial routes that end in the same city and have the same cities left to visit. Each state keeps a row of yes/no answers. For example, a yes at position 3 means a path can reach that state with a new cost exactly 3 above twice its old minimum.

An extension moves each yes to the right by a known amount. Combining paths takes the union of their yes positions. Because every shift is nonnegative, an answer already beyond the right edge can never move back into view during that update. The row runs from 0 to **2 × n**. The new minimum is at most *n* above twice the old minimum, and the next active window extends another *n* beyond that.

The new proof shows why these shifts, cutoffs and the final choice of the first yes work. It also gives the conditions needed when joining partial routes to their last few cities. Every full tour must be represented, and every yes must come from a real choice. We tested those conditions in the program. A separate proof would be needed to show that the program always meets them.

## 6. How to read a Lean statement

Open [PoolCore.lean](proof/PoolCore.lean) and search for `theorem signedOptimal`. The line just before the proof begins ends like this.

```lean
∀ y, signedDot v w coords x ≤ signedDot v w coords y := by
```

Read it aloud as **“For every feasible tour y, the cost of our tour x is at most the cost of y.”** This includes ties. The word “feasible” is built into the collection that x and y come from. The lines above give the conditions. Every tour uses the same number of edges, the digits describe the shifted prices, the starting pools cover the tours, and the run follows the update rules.

Fractions can be put in a common unit. A fixed amount added to every edge adds the same amount to every tour, because every tour uses exactly *n* edges. Both operations preserve the winner. Lean handles the common integer unit and the uniform shift. The programs convert the original fractions and check the returned price.

| If you see | Read it as |
|:--|:--|
| `∀ y` or `∃ y` | For every y, or there exists a y |
| `P → Q` or `P ↔ Q` | If P then Q, or each implies the other |
| `P ∧ Q` | Both must hold |
| `:= by` | The claim ends here and its proof begins |
| `omega` | Have Lean check this step using integer arithmetic |

### Where to look next

| File | Search for | Question it answers |
|:--|:--|:--|
| [PoolCore.lean](proof/PoolCore.lean) | `exactOffset`, `firstIsOptimal`, `signedOptimal` | Why can a remainder query find the true winner? |
| [Active.lean](proof/Active.lean) | `listCover`, `groupSignedOptimal` | How can we regroup tours and still keep every contender? |
| [Transfer.lean](proof/Transfer.lean) | `cutExact`, `firstOptimal`, `checkedTour` | When do the rows of yes/no answers certify the returned cost? |

**What can we be certain of?** Lean checked the mathematical conclusions for every input meeting their stated conditions. That is stronger than trying many examples. Correctness of the graph encoding, the tensor computation and the actual software still depends on separate arguments and tests. The timing question needs a separate comparison.

## 7. Should the solver at least tie Held–Karp?

**Yes on the minimum price.** If two exact solvers finish the same problem, they must agree on the minimum cost or agree that no tour exists. They can return different routes when several tie. The C++ prototype matched the minimum on all 57 benchmark graphs.

**Time is different.** On five sparse graphs with 22 cities and three outgoing edges per city, these were the median times.

| Solver | Median time |
|:--|--:|
| Dense Held–Karp | 76.165 ms |
| Our C++ prototype | 0.359 ms |
| Memoized Held–Karp | 0.047 ms |

Dense Held–Karp fills a large table, including entries for paths it can never reach. The prototype skips many impossible paths. It beat the dense table on 20 of 57 graphs, all the sparse cases with 16, 18, 20 or 22 cities.

Memoized Held–Karp follows available edges and saves answers at branches. When only one move is possible, it takes it directly. It beat the prototype on every graph. Our prototype does extra work because it processes the prices one binary digit at a time.

To see what the extra passes cost, we multiplied every price on the five 22-city graphs by 4,096. That adds 12 trailing zero bits and leaves every tour in the same order. In a separate experiment the prototype took about 43% longer. The median change for memoized Held–Karp was under 1%. We compared each graph with itself before taking the median. [See the data](results/precision/summary.csv).

### Where is the proposed improvement?

The draft tackles how fast the work grows as we add cities. [Classical Held–Karp](https://arxiv.org/abs/2405.03018) has a factor of 2ⁿ in its running time. For prices described with a polynomial number of bits, the draft’s full method aims for a running time that eventually grows more slowly than every fixed exponential such as 1.5ⁿ. It does this by grouping possible tours and asking whether any group member satisfies a small cost test, even when the prices themselves have many digits.

The full argument depends on keeping those groups small and answering the questions efficiently. The tested C++ program still tracks subsets. It has no such growth guarantee. Even a better growth rate for the full method would leave open how large a graph must be before it wins. The [technical report](TENSOR.md) explains which parts were implemented and tested.

## 8. Can we run the theoretical speedup?

We can now run the deterministic steps together, including the code that chooses when to use recursion. That choice matters. Imagine getting a large counting problem and deciding whether to count directly or pay the cost of breaking it into smaller problems. The published analysis gives a very conservative rule for when the second choice pays off in its running-time bound.

Our three-city example took 58 questions. The largest counting problem had 374 binary connections. We then forced the program to divide the edges into more groups and to use bigger pools. It still found the right tour. This time the largest problem had 9,156 connections. **Both runs chose direct counting every time.**

[Two short Lean theorems](proof/Schedule.lean) explain why. For our implementation to choose the published recursive step, just writing down its network size parameter in binary would take at least 2⁸⁵ bits. That is roughly 39 trillion trillion bits for the size alone. The argument says nothing about how soon a different way of counting could work.

This is why the practical question remains open. The [implementation notes](DETERMINISTIC.md) show how to run the examples and how to tell which path the program used.
