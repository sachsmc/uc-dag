/* pkgdown glue: adds the shared site switcher, GitHub link and colour-mode control to
   the pkgdown navbar. site/sync-theme.mjs concatenates theme.js and this file into
   r-pkg/pkgdown/extra.js. */
(function () {
  "use strict";
  function mount() {
    var nav = document.querySelector("nav.navbar");
    if (!nav || nav.querySelector(".uc-navbar-tools") || !window.UCTheme) return;
    var brand = nav.querySelector(".navbar-brand");
    // The brand links to the pkgdown home page (r/index.html); the overview is one level up.
    var home = new URL(brand ? brand.getAttribute("href") : "index.html", location.href);
    var overview = new URL("../", home);
    var tools = document.createElement("div");
    tools.className = "uc-navbar-tools";
    tools.appendChild(UCTheme.switcher(overview, "R package"));
    tools.appendChild(UCTheme.githubLink());
    tools.appendChild(UCTheme.toggle());
    (nav.querySelector("#navbar") || nav.querySelector(".container")).appendChild(tools);
    UCTheme.apply();
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", mount);
  else mount();
})();
