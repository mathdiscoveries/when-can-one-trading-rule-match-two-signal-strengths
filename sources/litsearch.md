# Search log

> This package omits the external scripts described here.

Claim: A sharp memory threshold for adapting to unknown signal strength in predictable returns
Pod: martingale-power-with-unknown-tick-sizes-synthesis; role: novelty.
Written with the external script (the literature-search skill).

## Restatements

Order note: this section was written after the first search rounds, not before them as the brief asks. The two field-specific query sets below were nevertheless issued separately.

Scope note: the brief gives the claim in words, without the formal model. The model used here is the reader's reconstruction, so both translations are SEARCH LEADS, not proved equivalences.

Working reading. Null: price directions are fair coin flips. Alternative: the next direction is biased by an amount (the signal strength) that depends on the last m directions (the pattern, length m). Strengths are local, so the best level-alpha test at each one has limiting power strictly between alpha and 1. A trading rule is a nonnegative capital process under the null, hence a level-alpha, possibly randomized, test. Assertion: for two distinct fixed local strengths, one rule attains the best power at both in the limit if and only if m tends to infinity; for each fixed m the worst-case loss has a positive limit given by a Brownian optimization.

- **A. High-dimensional Gaussian signal detection (statistics).** Uncertain translation. Contexts of length m map to d = 2^m coordinates of a Gaussian shift; the bias at each context maps to a mean with unknown sign and common size; signal strength maps to the radius of the mean vector; the trading rule maps to one test of level alpha. Quantifiers: two fixed radii, level fixed, d fixed against d growing. Question: is one test asymptotically most powerful for the sign mixture at both radii exactly when d grows? Field terms: adaptive detection, chi-square test, minimax second-kind error, power envelope, no uniformly most powerful test.
- **B. Stochastic control of Brownian motion (goal reaching and quantile hedging).** Uncertain translation. Capital maps to a portfolio value started at alpha under the pricing measure; rejection maps to reaching 1 by the deadline; the two strengths map to two real-world drift laws; the power loss maps to the shortfall from the best success probability, minimized in the worst case over the two laws. Question: does one claim with price alpha maximize the success probability under both laws? Field terms: outperformance probability, quantile hedging, digital option, drift uncertainty, Neyman-Pearson.

Outcome by restatement:

| restatement | source | query | outcome or limitation |
|---|---|---|---|
| A | keyed Scholar | asymptotically optimal test simultaneously against two local alternatives unknown signal amplitude dimension tends to infinity Gaussian shift random signs | engine unavailable (no key file); free sources used |
| A | web search | adaptive test unknown signal strength no uniformly most powerful test fixed dimension random signs Gaussian sequence, power envelope attained simultaneously at two alternatives as dimension tends to infinity | found Ji and Nussbaum (arXiv:1210.8162); relative |
| A | DataCite | Ingster AND (adaptive OR minimax) AND testing | found Ingster, WIAS preprint 514; relative, abstract only |
| B | keyed CORE | outperformance probability quantile hedging unknown drift Brownian motion robust | engine unavailable (no key file); free sources used |
| B | web search | quantile hedging unknown drift one strategy optimal for all drift magnitudes digital option maximize probability of reaching goal Bayesian drift uncertainty two values Neyman-Pearson composite alternative | found Browne (drift-free optimal policy for one stock); relative |
| B | arXiv | abs:"quantile hedging" AND abs:drift | 1 record, title only, not relevant to two drifts |

Specialization check. A growing-dimension detection theorem could at most supply the "if" direction. It says nothing at a fixed pattern length, so it could not supply the "only if" direction or the exact fixed-length loss.

## Budget

Read 2026-12-23T10:09:28Z (the external script -b, exit 4):

```
scholar provider: serpapi (requested: auto)
caps: SERPER_HOUR_STOP=200 SERPER_DAY_STOP=1500 SERPER_POD_MONTH_CAP=250 SERPER_CREDIT_CAP=52400 SCHOLAR_HOUR_STOP=45 SCHOLAR_MONTH_FLOOR=6 POD_SCHOLAR_MONTH_CAP=40 CORE_MINUTE_CAP=8 CORE_DAY_CAP=950
scholar searches this month, all pods: 0
core requests in the last minute: 0; today (UTC): 0
reservations with no outcome: 0 in flight, 0 abandoned (both counted toward the caps)
request failed: cannot read key file [local key directory]/serpapi.key (FileNotFoundError)
```

Not recorded: 1 lines on the local ledger and on other searches' usage.

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-23T10:09:57Z | arxiv |  |  | all:"predictable returns" AND all:martingale AND all:power | 0 | 0 | records/20261223T100957Z-arxiv-all-predictable-returns-and-all-martinga.json |
| 2026-12-23T10:09:58Z | datacite |  |  | martingale AND betting AND power | 10 | 10 | records/20261223T100958Z-datacite-martingale-and-betting-and-power.json |
| 2026-12-23T10:09:58Z | hexagon |  |  | optimal power test martingale unknown signal strength predictable returns | 0 | 0 | records/20261223T100958Z-hexagon-optimal-power-test-martingale-unknown-si.json |
| 2026-12-23T10:09:58Z | oeis |  |  | martingale betting | 3 | 3 | records/20261223T100958Z-oeis-martingale-betting.json |
| 2026-12-23T10:09:58Z | zbmath |  |  | adaptive testing unknown signal strength |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-23T10:10:04Z | oeis |  |  | de Bruijn binary words pattern length coin tossing | 3 | 3 | records/20261223T101004Z-oeis-de-bruijn-binary-words-pattern-length-co.json |
| 2026-12-23T10:10:08Z | arxiv |  |  | abs:"signal strength" AND abs:adaptive AND abs:"most powerful" AND abs:asymptotic | 0 | 0 | records/20261223T101008Z-arxiv-abs-signal-strength-and-abs-adaptive-and.json |
| 2026-12-23T10:10:08Z | zbmath |  |  | uniformly most powerful test random signs Gaussian |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-23T10:10:11Z | hexagon |  |  | adaptive test two signal strengths high-dimensional Gaussian random signs power envelope | 0 | 0 | records/20261223T101011Z-hexagon-adaptive-test-two-signal-strengths-high.json |
| 2026-12-23T10:10:14Z | arxiv |  |  | abs:betting AND abs:martingale AND abs:optimal AND abs:power AND abs:unknown | 0 | 0 | records/20261223T101014Z-arxiv-abs-betting-and-abs-martingale-and-abs-o.json |
| 2026-12-23T10:10:15Z | datacite |  |  | Ingster AND (adaptive OR minimax) AND testing | 22 | 10 | records/20261223T101015Z-datacite-ingster-and-adaptive-or-minimax-and-test.json |
| 2026-12-23T10:10:20Z | arxiv |  |  | abs:"power envelope" AND abs:"nuisance parameter" | 2 | 2 | records/20261223T101020Z-arxiv-abs-power-envelope-and-abs-nuisance-para.json |
| 2026-12-23T10:10:29Z | datacite |  |  | predictability AND returns AND (memory OR momentum) AND test | 104 | 10 | records/20261223T101029Z-datacite-predictability-and-returns-and-memory-or.json |
| 2026-12-23T10:10:32Z | hexagon |  |  | testing Markov dependence growing memory asymptotic power | 0 | 0 | records/20261223T101032Z-hexagon-testing-markov-dependence-growing-memory.json |
| 2026-12-23T10:10:32Z | zbmath |  |  | martingale test power betting | 2 | 2 | records/20261223T101032Z-zbmath-martingale-test-power-betting.json |
| 2026-12-23T10:10:33Z | arxiv |  |  | abs:"order of a Markov chain" AND abs:testing | 5 | 5 | records/20261223T101033Z-arxiv-abs-order-of-a-markov-chain-and-abs-test.json |
| 2026-12-23T10:11:54Z | openalex |  |  | simultaneously asymptotically optimal test unknown signal amplitude Gaussian shift high dimension chi-square test |  | 0 | error: HTTP 429: Anonymous search is temporarily rate-limited while the search cluster is under elevated load. Please retry in 40s, or use a free API key for uninterrupted access: https://openalex.org/rest-api.; api.openalex.org stopped until 2026-12-23T10:12:35Z |
| 2026-12-23T10:11:54Z | zbmath |  |  | adaptive testing unknown signal strength |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-23T10:11:55Z | datacite |  |  | [internal project name redacted] AND (martingale OR betting OR power) | 0 | 0 | records/20261223T101155Z-datacite-[redacted]-and-martingale-or-betting-or-po.json |
| 2026-12-23T10:11:55Z | s2 |  |  | adaptive optimal test unknown signal strength random signs power envelope |  | 0 | error: api.semanticscholar.org stopped until 2026-12-23T11:21:33Z: HTTP 429 stating no period: 5335 s (strike 4); nothing sent |
| 2026-12-23T10:11:56Z | openalex |  |  | maximin randomized test two alternatives Brownian motion drift magnitude |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:12:35Z: HTTP 429, Retry-After: 40; nothing sent |
| 2026-12-23T10:11:57Z | s2 |  |  | testing predictability of returns betting martingale optimal power |  | 0 | error: api.semanticscholar.org stopped until 2026-12-23T11:21:33Z: HTTP 429 stating no period: 5335 s (strike 4); nothing sent |
| 2026-12-23T10:11:58Z | openalex |  |  | testing randomness against Markov chain growing order asymptotic power |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:12:35Z: HTTP 429, Retry-After: 40; nothing sent |
| 2026-12-23T10:11:59Z | openalex |  |  | betting martingale test power unknown alternative predictable coin bias memory |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:12:35Z: HTTP 429, Retry-After: 40; nothing sent |
| 2026-12-23T10:12:14Z | datacite |  |  | Browne AND (goal OR deadline) AND portfolio | 4 | 4 | records/20261223T101214Z-datacite-browne-and-goal-or-deadline-and-portfoli.json |
| 2026-12-23T10:12:55Z | zbmath |  |  | minimax detection chi-square test Gaussian sequence |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-23T10:13:15Z | zbmath |  |  | digital options probability reaching goal deadline |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-23T10:14:00Z | openalex |  |  | simultaneously asymptotically optimal test unknown signal amplitude Gaussian shift high dimension |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:14:05Z: HTTP 429, Retry-After: 34; nothing sent |
| 2026-12-23T10:14:02Z | openalex |  |  | maximin randomized test two alternatives Brownian motion drift magnitude |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:14:05Z: HTTP 429, Retry-After: 34; nothing sent |
| 2026-12-23T10:14:03Z | openalex |  |  | testing randomness against Markov chain growing order asymptotic power |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:14:05Z: HTTP 429, Retry-After: 34; nothing sent |
| 2026-12-23T10:15:43Z | arxiv |  |  | abs:"adaptive test" AND abs:"unknown signal" | 1 | 1 | records/20261223T101543Z-arxiv-abs-adaptive-test-and-abs-unknown-signal.json |
| 2026-12-23T10:15:43Z | openalex |  |  | adaptive detection of a signal of growing dimension |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:16:13Z: HTTP 429, Retry-After: 35; nothing sent |
| 2026-12-23T10:15:43Z | zbmath |  |  | adaptive detection signal growing dimension |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-23T10:15:51Z | arxiv |  |  | abs:"quantile hedging" AND abs:drift | 1 | 1 | records/20261223T101551Z-arxiv-abs-quantile-hedging-and-abs-drift.json |
| 2026-12-23T10:17:22Z | openalex |  |  | adaptive detection of a signal of growing dimension |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:17:24Z: HTTP 429, Retry-After: 39; nothing sent |
| 2026-12-23T10:19:17Z | openalex |  |  | adaptive detection of a signal of growing dimension |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:19:55Z: HTTP 429, Retry-After: 38; nothing sent |
| 2026-12-23T10:19:51Z | openalex |  |  | adaptive detection of a signal of growing dimension |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:19:55Z: HTTP 429, Retry-After: 38; nothing sent |
| 2026-12-23T10:20:41Z | openalex |  |  | adaptive detection of a signal of growing dimension |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:21:01Z: HTTP 429, Retry-After: 30; nothing sent |
| 2026-12-23T10:20:42Z | openalex |  |  | maximin randomized test two alternatives Brownian motion drift magnitude |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:21:01Z: HTTP 429, Retry-After: 30; nothing sent |
| 2026-12-23T10:21:19Z | openalex |  |  | adaptive detection of a signal of growing dimension |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:21:29Z: HTTP 429, Retry-After: 10; nothing sent |
| 2026-12-23T10:21:39Z | openalex |  |  | adaptive detection of a signal of growing dimension | 516785 | 10 | records/20261223T102139Z-openalex-adaptive-detection-of-a-signal-of-growin.json |
| 2026-12-23T10:22:36Z | openalex |  |  | simultaneously asymptotically optimal test unknown signal amplitude Gaussian shift high dimension |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:22:40Z: HTTP 429, Retry-After: 10; nothing sent |
| 2026-12-23T10:22:38Z | openalex |  |  | maximin randomized test two alternatives Brownian motion drift magnitude |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:22:40Z: HTTP 429, Retry-After: 10; nothing sent |
| 2026-12-23T10:22:40Z | openalex |  |  | testing randomness against Markov chain growing order asymptotic power |  | 0 | error: HTTP 429: Anonymous search is temporarily rate-limited while the search cluster is under elevated load. Please retry in 15s, or use a free API key for uninterrupted access: https://openalex.org/rest-api.; api.openalex.org stopped until 2026-12-23T10:22:55Z |
| 2026-12-23T10:22:41Z | openalex |  |  | betting martingale test power unknown alternative predictable coin bias memory |  | 0 | error: api.openalex.org stopped until 2026-12-23T10:22:55Z: HTTP 429, Retry-After: 15; nothing sent |
| 2026-12-23T10:23:05Z | openalex |  |  | simultaneously asymptotically optimal test unknown signal amplitude Gaussian shift high dimension |  | 0 | error: HTTP 429: Anonymous search is temporarily rate-limited while the search cluster is under elevated load. Please retry in 11s, or use a free API key for uninterrupted access: https://openalex.org/rest-api.; api.openalex.org stopped until 2026-12-23T10:23:16Z |
| 2026-12-23T10:23:22Z | openalex |  |  | simultaneously asymptotically optimal test unknown signal amplitude Gaussian shift high dimension | 9755 | 10 | records/20261223T102322Z-openalex-simultaneously-asymptotically-optimal-te.json |
| 2026-12-23T10:23:40Z | openalex |  |  | maximin randomized test two alternatives Brownian motion drift magnitude |  | 0 | error: HTTP 429: Anonymous search is temporarily rate-limited while the search cluster is under elevated load. Please retry in 15s, or use a free API key for uninterrupted access: https://openalex.org/rest-api.; api.openalex.org stopped until 2026-12-23T10:23:55Z |
| 2026-12-23T10:23:57Z | openalex |  |  | maximin randomized test two alternatives Brownian motion drift magnitude |  | 0 | error: HTTP 429: Anonymous search is temporarily rate-limited while the search cluster is under elevated load. Please retry in 14s, or use a free API key for uninterrupted access: https://openalex.org/rest-api.; api.openalex.org stopped until 2026-12-23T10:24:11Z |
| 2026-12-23T10:24:14Z | openalex |  |  | maximin randomized test two alternatives Brownian motion drift magnitude | 28 | 10 | records/20261223T102414Z-openalex-maximin-randomized-test-two-alternatives.json |
| 2026-12-23T10:24:32Z | openalex |  |  | testing randomness against Markov chain growing order asymptotic power |  | 0 | error: HTTP 429: Anonymous search is temporarily rate-limited while the search cluster is under elevated load. Please retry in 10s, or use a free API key for uninterrupted access: https://openalex.org/rest-api.; api.openalex.org stopped until 2026-12-23T10:24:43Z |

## Web search

Times are from progress.log.

| time_utc | query | returned | outcome |
|---|---|---|---|
| 2026-12-23T10:09:27Z | adaptive test unknown signal strength no uniformly most powerful test fixed dimension random signs Gaussian sequence, power envelope attained simultaneously at two alternatives as dimension tends to infinity | 10 | ok |
| 2026-12-23T10:09:28Z | testing martingale coin flips predictable from last k outcomes, unknown bias strength, optimal power betting strategy, memory length tends to infinity, randomized test, Brownian limit | 10 | ok |
| 2026-12-23T10:09:50Z | maximin test Brownian motion drift two unknown magnitudes power regret "power envelope" weighted average power nuisance parameter nearly optimal tests Elliott Müller Watson | 10 | ok |
| 2026-12-23T10:09:50Z | quantile hedging unknown drift one strategy optimal for all drift magnitudes digital option maximize probability of reaching goal Bayesian drift uncertainty two values Neyman-Pearson composite alternative | 10 | ok |
| 2026-12-23T10:11:51Z | Ingster Suslina chi-square test asymptotically minimax all radii Gaussian shift growing dimension "does not depend on" radius adaptive signal strength uniform prior on sphere signs | 10 | ok |
| 2026-12-23T10:11:52Z | arXiv 2026 martingale power unknown tick sizes conjecture betting test coin flips powerful e-process unknown step size | 10 | ok |
| 2026-12-23T10:11:53Z | momentum pattern last m price moves binary market asymptotic arbitrage optimal test unknown bias epsilon "for every fixed" memory adaptive trading strategy power two alternatives | 9 | ok |
| 2026-12-23T10:15:22Z | Ingster Suslina adaptive detection high-dimensional signal chi-square asymptotically optimal Gaussian vector dimension n to infinity known radius Euclidean ball sharp asymptotics error probabilities Φ (arxiv.org only) | 10 | ok |
| 2026-12-23T10:15:22Z | predictive regression optimal test unknown persistence local alternatives no uniformly most powerful test return predictability betting martingale sign memory length (arxiv.org only) | 10 | ok |
| 2026-12-23T10:15:23Z | testing uniformity against Markov chain binary sequence order growing serial test Good chi-square asymptotic optimality local alternatives | 10 | ok |
| 2026-12-23T10:16:45Z | Ingster Suslina "Adaptive detection of a signal of growing dimension" abstract minimax Gaussian unknown radius l_p ball removed loss adaptation log log | 10 | ok |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | screen | https://arxiv.org/abs/2608.21694 | Gaussian-efficient testing by betting on the mean of bounded data | relative | When the data are iid, its limiting width matches that of the central limit theorem. [Mean testing for bounded data; no predictive pattern, no pattern length, no two-strength necessity result.] |
| C2 | screen | https://arxiv.org/abs/1109.5316 | Outperformance Portfolio Optimization via the Equivalence of Pure and Randomized Hypothesis Testing | relative | this stochastic control problem can be formulated as a composite pure hypothesis testing problem. [Gives the trading and testing link under one real-world law; no comparison of two signal strengths.] |
| C3 | screen | https://arxiv.org/abs/0802.4311 | Multistep Bayesian strategy in coin-tossing games and its application to asset trading games in continuous time | relative | the growth rate of Markovian strategy is non-decreasing in k. [Closest pattern-length setting, but the criterion is capital growth rate, not power at local strengths.] |
| C4 | screen | https://arxiv.org/abs/1512.06582 | Asymptotic pricing in large financial markets | relative | Connection between asymptotic arbitrage and behavior of the alpha-quantile price is shown. [Neyman-Pearson pricing for a given sequence of markets; no unknown strength or memory.] |
| C5 | screen | https://doi.org/10.1239/aap/1037990953 | Distribution of the number of words with a prescribed frequency and tests of randomness | relative | The form of the optimal linear test based on these statistics is established. [Abstract read only; optimality is within linear word-count statistics, with no two-strength adaptation.] |
| C6 | screen | https://arxiv.org/abs/2412.02640 | On the optimality of coin-betting for mean estimation | relative | we fully describe the set of all admissible e-variables and e-processes, and identify the corresponding minimal complete class. [Class optimality, not attained power at two strengths.] |
| C7 | web | https://arxiv.org/abs/1210.8162 | Sharp adaptive nonparametric testing for Sobolev ellipsoids | relative | since these two types of tests can never coincide, there is no uniformly most powerful test for N(0, Sigma) against {N(mu1, Sigma), N(mu2, Sigma)}. [Same two-alternative argument, but adaptation is over ellipsoid size; no pattern length and no exact loss.] |
| C8 | datacite | https://doi.org/10.20347/wias.preprint.514 | Adaptive detection of high-dimensional signal | relative | We describe the sets Theta_n such that adaptation is possible without loss of efficiency. [Abstract read only; growing-dimension Gaussian vectors, so it gives no fixed-length necessity or fixed-length loss.] |
| C9 | web | https://doi.org/10.1239/aap/1029955147 | Reaching goals by a deadline: digital options and continuous-time active portfolio management | relative | For one special case, namely that of a single stock with constant coefficients, the optimal policy is independent of the underlying drift. [Abstract read only; known one-dimensional drift direction, no pattern-length threshold.] |
| C10 | arxiv | https://arxiv.org/abs/2512.19843 | Numerical Analysis of Test Optimality | relative | this form of power envelope may be unattainable by the power of any single test. [General numerical framework; not this model.] |
| C11 | web | https://elib.bsu.by/bitstream/123456789/279001/1/26-37.pdf | On the power of tests of multidimensional discrete uniformity used for statistical analysis of random number generators (Russian) | relative | An alternative H1 is assumed to be a Markov chain of some arbitrary fixed finite order. [English abstract read; power of two given tests, not optimality or adaptation.] |
| C12 | arxiv | https://arxiv.org/abs/1301.0148 | Markov Chain Order estimation with Conditional Mutual Information | irrelevant | Title screen: order estimation. |
| C13 | openalex | https://openalex.org/W7248654848 | Adaptive detection of a signal of growing dimension. I | relative | Title only, not read: 'signal of growing dimension'. [By title a growing-dimension setting; may overlap the sufficiency direction. Relation provisional.] |
| C14 | openalex | https://openalex.org/W7248471011 | Adaptive detection of a signal of growing dimension. II | relative | Title only, not read: 'signal of growing dimension'. [By title a growing-dimension setting; may overlap the sufficiency direction. Relation provisional.] |

## Unavailable

- core: the external script exit 4 at 2026-12-23T10:09:58Z: "request failed: cannot read key file [local key directory]/coreapi.key (FileNotFoundError)"
- core: the external script exit 4 at 2026-12-23T10:09:59Z: "request failed: cannot read key file [local key directory]/coreapi.key (FileNotFoundError)"
- scholar: the external script exit 4 at 2026-12-23T10:09:58Z: "request failed: cannot read key file [local key directory]/serpapi.key (FileNotFoundError)"
- scholar: the external script exit 4 at 2026-12-23T10:09:59Z: "request failed: cannot read key file [local key directory]/serpapi.key (FileNotFoundError)"

## Not searched

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

- Google Scholar and CORE: both keyed engines failed because their key files are missing; no result from either was seen. The restatements were searched on free sources instead.
- Semantic Scholar: rate-limited, no query succeeded.
- OpenAlex: rate-limited for most attempts; three queries succeeded, while the Markov-chain and betting-martingale queries never did.
- zbMATH Open: most queries returned a proxy error; only one query returned records.
- Ingster, WIAS preprint 514 (1999): abstract read from DataCite; the full text could not be fetched from the WIAS hosts.
- Ingster and Suslina, "Adaptive detection of a signal of growing dimension" I and II (2001, 2002), and their 2003 Springer monograph: not read; known only through citations.
- Elliott, Mueller and Watson, "Nearly optimal tests when a nuisance parameter is present under the null hypothesis" (2015): not read; the host refuses automated fetches.
- Browne (1999), the 2002 word-frequency paper: abstracts only; full texts are behind the publisher site.
- The formal statement and proof of the claim were not in the brief, so comparisons use its wording and the reconstruction under Restatements.
- Paywalled books, theses, seminar notes and unindexed manuscripts.
