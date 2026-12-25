<!-- The prose of the "Grand tour" page (/tour/). site/build-pages.mjs renders it and puts the
     interactive display from disseminate/probability-tour/probability-tour.html at @TOUR@.
     A button with data-tour='{...}' sets the display's controls; see tourPage() there. -->

A causal graph limits which data can be observed. This page lets you *see* those limits for three graphs that connect a treatment $X$, an outcome $Y$ and a third variable $Z$, all binary.

| Model | Hidden causes | Effect of $X$ on $Z$ |
|---|---|---|
| <span class="tour-iv">Instrumental variable (IV)</span> | one shared by $X$ and $Z$, another shared by $X$ and $Y$ | ruled out |
| <span class="tour-uc">Unrelated confounding (UC)</span> | the same two, independent of each other | allowed |
| <span class="tour-full">Full confounding</span> | one shared by all three variables | allowed |

Every IV model is also a UC model, and every UC model is also a full confounding model. So the three regions below are nested. The question is how much room there is between them.

@TOUR@

## What you are looking at

The data are described by eight probabilities, $p(xyz) = P(X=x, Y=y, Z=z)$. We hold $P(Z=1)$ at one half, which leaves **six** free dimensions. Nobody can draw a six-dimensional shape, but we can look at its shadow on a flat screen. A point is shaded when some distribution allowed by the model casts its shadow there.

All three panels always use the same direction and the same scale. The dashed line repeats the IV outline, so anything beyond it is allowed by the larger model and ruled out by IV.

## Four things to try

### 1. Compare the three shapes

<button type="button" class="uc-try" data-tour='{"projection":"0","focus":"center","zoom":0}'>Show the first view</button>

The axes are two of the eight probabilities, $a = p(000)$ and $b = p(011)$. Both have $X = 0$, with opposite outcomes and opposite values of $Z$. Full confounding allows the whole square. IV allows only the triangle $a + b \le \tfrac12$. UC lies between them, and its boundary is **curved**: $\sqrt a + \sqrt b \le 1$.

### 2. Look closely at the curve

<button type="button" class="uc-try" data-tour='{"projection":"0","focus":"shoulder","zoom":2}'>Zoom in on the boundary</button>

The curve bends *inward*. Take one population at $(a,b) = (0.5,\ 0.086)$ and another at $(0.086,\ 0.5)$. Both are on the boundary, so each fits UC. Mix them half and half, and you land at $(0.293,\ 0.293)$. There $\sqrt a + \sqrt b = 1.08$, which is more than 1, so the mixture does **not** fit UC.

This is what makes the model hard. The usual methods for causal bounds rely on linear programming, which needs flat sides and no inward bends.

### 3. Take the grand tour

<button type="button" class="uc-try" data-tour='{"projection":"tour","focus":"center","zoom":0,"play":true}'>Play the tour</button>

One view can mislead, so the tour turns the shapes slowly through many directions. Watch the middle panel. Where the shading passes the dashed line, there are data that UC can explain and IV cannot. In many directions the two outlines nearly coincide: from there, the models look almost the same.

Pause at any time, or drag the slider. **Projection loadings** shows how much each of the eight probabilities contributes to the two axes.

### 4. Zoom in on a corner

<button type="button" class="uc-try" data-tour='{"projection":"0","focus":"corner","zoom":2}'>Go to the corner</button>

At the top right corner, $a = b = \tfrac12$. Everyone has $X = 0$, and $Y$ always equals $Z$. Only full confounding can produce this. If $Y$ and $Z$ have unrelated causes and treatment never varies, nothing can make them agree.

## Why the difference matters

When the data fall outside the IV region but inside the UC region, they reject the IV model. The more dangerous case is data *inside* both. Then nothing in the data says which graph is right, and the two can still disagree about the effect of treatment. In one example, IV puts the average effect of $X$ on $Y$ between 0.44 and 0.64, while UC allows anything from −0.2 to 0.8, including no effect at all. The [article on treatment effect bounds](../r/articles/ate-bounds.html) works through such cases.

## Reading the pictures with care

- **A shadow loses information.** If a point is outside a shadow, the model rules it out. If it is inside, only *some* distribution with that shadow is allowed.
- **IV and full confounding are drawn exactly.** Each is the outline of finitely many corner points: 12 for IV and 16 for full confounding.
- **UC in the tour is drawn slightly too small.** It is filled in by 512 flat-sided pieces, each inside the true region. In the four diagonal views it is drawn from the exact curve, to within a millionth.

<details>
<summary>Where does the curve come from?</summary>

Let $u$ be the share of people with $Z = 0$ when untreated, and $v$ the share with $Y = 0$ when untreated. The hidden causes are independent, so the share with both is $uv$. Everyone counted in $a = p(000)$ is untreated with $Y = 0$ and $Z = 0$, so $a \le uv$. In the same way, $b \le (1-u)(1-v)$. Then

$$\sqrt a + \sqrt b \;\le\; \sqrt{uv} + \sqrt{(1-u)(1-v)} \;\le\; 1,$$

where the last step is the Cauchy–Schwarz inequality. Every point that satisfies the inequality, with $a$ and $b$ at most one half, can also be reached. That argument, and how the tour is computed, are in the [technical notes](https://github.com/sachsmc/uc-dag/blob/master/disseminate/probability-tour/README.md).

</details>

## Go further

- [Getting started](../r/articles/getting-started.html) introduces the model and the R package with small examples.
- [The characterization](../r/articles/characterization.html) gives the complete set of constraints.
- [The Lean book](../lean/) contains the proofs.
