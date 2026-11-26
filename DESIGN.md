# A multi-agent loop for mathematical research

A user starts a run with a question. The runner turns it into a precise problem specification, selects independent lines of attack, checks what each one produces, and uses the results to choose the next round. A new question can reuse an existing checker whenever the mathematical objects and the meaning of a successful check match. A new kind of claim needs its own check or a review path.

Live runs use one Codex orchestrator and three workers. The team chooses a model for each role in `team.json`. Each worker can use Codex or Claude Code. The team supplies the precise specification in a Markdown problem file. The default command runs an offline demonstration, and the placeholder verifier records open submissions for manual review. [Run and customize the starter](README.md)

## What changes between problems

Each problem supplies the following contract. A prompt can fill in these fields and select checkers from a registry. An attached paper or problem number can resolve ambiguities in the prompt. If two plausible readings lead to different research targets and the source does not settle the choice, surface both readings before launching an expensive run.

| Field | What it determines |
|---|---|
| Statement and scope | Domain, assumptions, quantifiers, parameters, instance or family, and a source if applicable |
| Goal and baseline | What result would answer the question, what is already known under the same assumptions, and what smaller result would count as progress |
| Artifact types | What agents may submit, such as a graph, a superstring, an estimator, a bound certificate, or a proof with outstanding lemmas |
| Verification | For each artifact type, which checker or reviewer handles it, what conclusion acceptance licenses, and how to report failure or uncertainty |
| Search resources | Available tools, starting examples, reference implementations or datasets, and the model and compute budget |

Three operations connect the runner to a problem.

```text
propose(problem, branch, relevant_history, budget) -> submission
check(problem, submission) -> findings
advance(problem, history, findings, remaining_budget) -> next_jobs or report
```

A submission states one claim, its scope, the artifact supporting it, and any claims it depends on. A finding records the exact conclusion established, the method, and the evidence or failing example. This lets a checker accept the feasible string in a submission claiming optimality while leaving the optimality claim open.

A reusable worker prompt can be this short.

> Work on {branch_question} under {statement_and_assumptions}. You have {tools_and_budget}. Start from {accepted_results} and account for {relevant_failed_attempts}. Return one precise claim, the artifact that supports it, and a way to check it. List any assumptions or lemmas still needed. If the approach fails, give the smallest example or obstacle that explains why.

## One round

1. **Select a question for each worker.** The orchestrator reads the accepted results and unresolved claims. For a conjecture, the constructor pursues a proof, the challenger searches for a counterexample, and the analyst proves a special case or identifies an invariant. For minimization, they can pursue a construction, stress-test the proposed method, and derive a lower bound respectively. Workers get the same baseline and initially work independently.
2. **Produce an artifact.** A worker can run a solver, write a proof, generate instances, or propose a lemma. It returns the artifact and the smallest claim it supports. If stuck, it returns the specific missing lemma or failing case.
3. **Check it independently.** Run a fixed checker outside the worker's editable workspace. Give a fresh critic the precise claim and artifact when the argument needs mathematical review. A critic can return a counterexample, a missing hypothesis, or a proof obligation. An informal proof that survives criticism remains available for expert review. A formal proof can be accepted once its statement, assumptions, and kernel check match the target.
4. **Record the result and choose the next job.** A valid construction can tighten one side of a bound. A counterexample closes the exact branch it refutes and becomes a regression case. An unresolved lemma becomes a smaller job. After repeated attempts with the same obstruction, try a different representation or spend the remaining budget on another branch.
5. **Stop on the declared target or a resource limit.** Return the best established claims, the artifacts that support them, and the unresolved obligations. Budget exhaustion is a run outcome. It supplies no mathematical evidence of impossibility.

Store each attempt with its parent, problem version, artifact, checker version, result, and cost. Record seeds, inputs, and tool versions for computational experiments. A lightweight implementation can use a single scheduler, SQLite, and a directory of artifacts. Checkpoint after verification, and deduplicate submissions so retries or parallel workers cannot count the same result twice.

## What verification looks like across the proposed problems

| Problem | Example job | What a successful check establishes |
|---|---|---|
| TSP | Find a tour through a given weighted instance | Checking the permutation, return edge, and cost gives a feasible upper bound. A matching certified lower bound gives instance optimality. An approximation-ratio claim requires an argument over the specified instance class. |
| Green's uniform-sum problem | Search given finite integer supports for independent laws with a uniform sum and a nonuniform factor | Check probability normalization, positivity on the stated supports, nonuniformity of a factor, and every convolution mass using exact arithmetic. A valid example refutes the conjecture. An exhausted grid covers only the searched supports and weights. |
| Shortest Common Superstring | Construct a string for a fixed input set | Check every original input is a substring and compute the length. Compare with an exact solver on small instances or certify a matching lower bound for optimality. |
| Ramsey number R(3,10) | Construct a triangle-free graph on 40 vertices with no independent set of size 10 | A checked graph proves R(3,10) ≥ 41. Conversely, a complete proof excluding all such 40-vertex graphs proves R(3,10) ≤ 40. A failed construction search leaves both possibilities alive. |
| Ramsey multiplicity of K₄ | Propose a coloring rule for arbitrarily large graphs | For an upper bound on the asymptotic minimum, verify the construction and derive its limiting monochromatic K₄ density. A count on a single coloring is a finite result. |
| Hypercube Turán density | Fix a forbidden subcube and choose the edge or vertex version | A finite checker can count retained edges or vertices and verify avoidance. An asymptotic lower bound on retained density needs a construction for growing dimensions and a density argument. |
| Statistics and sparse noisy linear regression | Compare estimators at fixed sample size, dimension, sparsity, design law, and noise level | A held-out evaluation measures the specified loss with uncertainty under that setup. A uniform recovery or sample-complexity claim needs a proof over the specified parameter class. |
| Binary deletion-channel capacity | Improve a bound at a specified deletion probability | Verify the achievability or converse argument, including any approximation error and the passage from finite blocks to capacity. Simulated decoding rates can guide the search. |
| Multiterminal rate distortion | Fix sources, encoder observations, decoder requirements, and distortion levels | A coding theorem can place a rate tuple in the achievable region. A converse can exclude a tuple. Either result can make progress while the full region remains unknown. |

Green's Problem 28 is a useful intake test. It uses independent random variables with finite supports in the integers, with uniformity on each variable's own support. For the alternative reading on the group ℤ/2ℤ, take independent X and Y with X uniform and P(Y = 1) = 1/3. Conditional on either value of Y, the sum is uniform, yet Y is biased on its support. The harness should attach this counterexample to the group variant alone. [Green's problem list, Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

The two Ramsey jobs above use Angeltveit's published interval 40 ≤ R(3,10) ≤ 41. Pair either successful check with the corresponding published bound to obtain the exact value. For K₄ multiplicity, an example of the construction-and-limit route is the use of graph blow-ups found by heuristic search. [Angeltveit's R(3,10) paper](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i4p30) · [New Ramsey Multiplicity Bounds and Search Heuristics](https://arxiv.org/abs/2206.04036)

## First end-to-end test

Give the harness the strings `AGT`, `GTC`, and `TCA`. One worker submits `AGTCA`. The substring checker records a feasible solution of length 5. Another worker observes that a string of length 4 has only two length-3 windows, while the instance requires three distinct ones. The controller can now record an optimum of 5 and attach both pieces of evidence. If the second worker times out, the report should still return the candidate and its certified upper bound.

Then try three deliberate failures. Submit a shorter string that omits an input. Submit the valid string with an unsupported claim of optimality. Submit the finite-group counterexample against Green's integer statement. The expected outcomes are a missing-substring witness, acceptance of feasibility alone, and a domain mismatch.

For a first evaluation, use small superstring instances with independently computed optima and one proof-oriented problem with known special cases. Give a single-worker baseline and the multi-agent runner equal total model and solver budgets. Compare the fraction of instances solved exactly, the cost to reach a checked result, and any unsupported claims promoted to the final report. This tests whether an extra worker adds more value than spending the same budget on one longer search.

There is a close precedent for the computational branch. DeepMind's published AlphaEvolve examples package the problem prompt, verification code, and starting program together. A proof-oriented run additionally needs a way to keep and revisit unresolved lemmas. [AlphaEvolve mathematical problem repository](https://google-deepmind.github.io/alphaevolve_repository_of_problems/)
