# A grand tour of binary observable probability spaces

Open [probability-tour.html](probability-tour.html) in a browser. The display is self-contained and works offline. The three panels use the same projection, scale and zoom. Start with a diagonal pair, or play the grand tour and pause or scrub to inspect a view. Select a projected corner as the zoom target. **Curved shoulder** centers a close-up where the UC boundary separates from the IV limit. **Projection loadings** gives the coefficients of the tour’s two axes.

## Common sample space

The coordinates are the joint probabilities $p_{xyz}=P(X=x,Y=y,Z=z)$ in repository order $(000,100,010,110,001,101,011,111)$. All panels fix $P(Z=1)=1/2$, so the ambient fully confounded region is a six-dimensional product of two tetrahedra, each scaled by one half. Fixing the instrument marginal makes the IV region a polytope in these joint coordinates. It also compares the models on the same affine slice. The tour acts on the six-dimensional contrast space tangent to the slice.

- **IV.** Enumerate the deterministic functions $X(Z)$ and $Y(X)$. Mixing them independently of $Z$ gives the convex hull of 12 distinct vertices.
- **Full confounding.** Choose any one $(x,y)$ cell in each instrument stratum, giving 16 vertices. The projected IV and fully confounded polygons are the convex hulls of their projected vertices.
- **Unrelated confounding.** Fix the response-type distribution $\alpha$ of $(Z(0),Z(1))$. In the UC transport representation, the observed laws with this fixed $\alpha$ form a polytope. Its generating laws take a deterministic $Y$ response type and assign an $X$ value to each of the four $Z$ response types. Intersect each such polytope with $P(Z=1)=1/2$ by using on-plane vertices and intersections of all vertex pairs that cross the plane. The grand tour projects the resulting polytopes from an evenly spaced simplex mesh for $\alpha$ and fills their union. The default 14-step mesh gives 512 nonempty sections. This is a finite inner approximation, including lower-dimensional type strata. At high zoom, its piecewise-linear edges can reflect mesh resolution. The browser uses convex hulls and weighted Minkowski sums in the projected plane to calculate each fiber’s shadow. [Repository proof of the UC response-type reduction](../../lean/UCConstraints/BilinearReduction.lean)

The 24 random target planes are drawn from orthonormalized Gaussian bases. The R code interpolates with principal-angle geodesics and keeps the axes oriented across adjacent segments. The seed and path are shared across the three panels. As with any projection, two overlapping shadows can contain different sets of original laws. [Cook, Buja, Lee and Wickham, *Grand Tours, Projection Pursuit Guided Tours and Manual Controls*](https://vita.had.co.nz/papers/tours.pdf)

## Diagnostic projections

Consider $a=p_{000}$ and $b=p_{011}$. The other three presets are relabelings. These axes are orthogonal after centering within each instrument stratum and have the same scale factor, so they can be labeled in joint probability units.

The fully confounded shadow is the square $0\le a,b\le 1/2$. The IV shadow is the triangle $a,b\ge 0,\ a+b\le 1/2$. In IV, the two selected events require opposing values of $Y(0)$, and $Y(0)$ is independent of $Z$. Each triangle vertex comes from a deterministic response.

The UC shadow consists of the points in the square satisfying $\sqrt a+\sqrt b\le 1$. With $u=P(Z(0)=0)$ and $v=P(Y(0)=0)$, the UC independence assumption gives $a\le uv$ and $b\le(1-u)(1-v)$. Cauchy–Schwarz gives the bound. Conversely, choose $u=v=\sqrt a$, route masses $a,b$ to $X=0$ in the two selected cells, and send the remaining mass to $X=1$. Take $Z(1)$ independent of $Z(0)$ and of the $Y$ types, with $P(Z(1)=0)=(1/2-a)/(1-a-b)$. The box and square-root constraints make this a valid probability and ensure $a+b<1$. For these views the displayed UC region uses 513 tangents to $b=(1-\sqrt a)^2$. The maximum vertical error along the curved part is below $6\times10^{-7}$.

## Reproduce

From the repository root, with R and the **jsonlite** package installed:

    Rscript disseminate/probability-tour/probability-tour.R --check

The script generates the browser file from [the R code](probability-tour.R) and [the rendering template](probability-tour.template.html). Pass a different output filename to keep the default file intact. Use **--mesh=22**, for example, for a finer UC mesh at higher rendering cost. Use an even mesh size to include the IV submodel exactly. Use **--fragment** with an explicit output filename to produce embeddable markup. You can also source the R file and call **probability_tour_data()** for the vertices, bases, and section recipes.
