/* Shared colour-mode switch and top-bar widgets for the project website (overview page,
   pkgdown site, Lean book and its API reference). Single source of truth: edit here, not
   the copies made by site/sync-theme.mjs and lean/scripts/assemble-web.mjs.

   The preference is stored in localStorage["theme"] as "light", "dark" or "auto", the
   same key and values as pkgdown's light switch (doc-gen4's legacy "system" is read as
   "auto"). The resolved mode ("light" or "dark") is written to both data-theme and
   data-bs-theme on <html>, which the stylesheets of all three sites key on. */
(function () {
  "use strict";
  if (window.UCTheme) return;

  var KEY = "theme";
  var CHOICES = ["light", "dark", "auto"];
  var media = window.matchMedia ? window.matchMedia("(prefers-color-scheme: dark)") : null;

  function stored() {
    var t = null;
    try { t = localStorage.getItem(KEY); } catch (e) { /* storage disabled */ }
    if (t === "system") t = "auto";
    return CHOICES.indexOf(t) >= 0 ? t : "auto";
  }
  function resolve(choice) {
    if (choice === "light" || choice === "dark") return choice;
    return media && media.matches ? "dark" : "light";
  }
  function apply(choice) {
    var mode = resolve(choice || stored());
    var root = document.documentElement;
    root.setAttribute("data-theme", mode);
    root.setAttribute("data-bs-theme", mode);
    var toggles = document.querySelectorAll(".uc-theme-toggle button[data-uc-theme]");
    for (var i = 0; i < toggles.length; i++) {
      toggles[i].setAttribute("aria-checked", String(toggles[i].getAttribute("data-uc-theme") === (choice || stored())));
    }
    return mode;
  }
  function set(choice) {
    try { localStorage.setItem(KEY, choice); } catch (e) { /* storage disabled */ }
    apply(choice);
  }

  var ICONS = {
    light: '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" aria-hidden="true"><circle cx="8" cy="8" r="3"/><path d="M8 1v1.5M8 13.5V15M1 8h1.5M13.5 8H15M3 3l1.1 1.1M11.9 11.9 13 13M3 13l1.1-1.1M11.9 4.1 13 3"/></svg>',
    dark: '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linejoin="round" aria-hidden="true"><path d="M13.5 9.6A5.8 5.8 0 0 1 6.4 2.5a5.8 5.8 0 1 0 7.1 7.1Z"/></svg>',
    auto: '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" aria-hidden="true"><circle cx="8" cy="8" r="6"/><path d="M8 2a6 6 0 0 1 0 12Z" fill="currentColor" stroke="none"/></svg>',
    github: '<svg viewBox="0 0 16 16" fill="currentColor" aria-hidden="true"><path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.013 8.013 0 0 0 16 8c0-4.42-3.58-8-8-8Z"/></svg>'
  };
  var LABELS = { light: "Light", dark: "Dark", auto: "Auto (follow the system setting)" };

  /** The three-way light / dark / auto control. */
  function toggle() {
    var group = document.createElement("div");
    group.className = "uc-theme-toggle";
    group.setAttribute("role", "radiogroup");
    group.setAttribute("aria-label", "Colour theme");
    var current = stored();
    CHOICES.forEach(function (choice) {
      var b = document.createElement("button");
      b.type = "button";
      b.setAttribute("role", "radio");
      b.setAttribute("data-uc-theme", choice);
      b.setAttribute("aria-checked", String(choice === current));
      b.title = LABELS[choice];
      b.setAttribute("aria-label", LABELS[choice]);
      b.innerHTML = ICONS[choice];
      b.addEventListener("click", function () { set(choice); });
      group.appendChild(b);
    });
    group.addEventListener("keydown", function (e) {
      if (e.key !== "ArrowLeft" && e.key !== "ArrowRight") return;
      var i = CHOICES.indexOf(stored()) + (e.key === "ArrowRight" ? 1 : -1);
      var next = CHOICES[(i + CHOICES.length) % CHOICES.length];
      set(next);
      group.querySelector('[data-uc-theme="' + next + '"]').focus();
      e.preventDefault();
    });
    return group;
  }

  /** Links between the three sites. `base` is the URL of the overview page's directory. */
  var SITES = [["Overview", ""], ["R package", "r/"], ["Lean book", "lean/"]];
  function switcher(base, current) {
    // A <div role="navigation">, not a <nav>: doc-gen4 styles every <nav> element.
    var nav = document.createElement("div");
    nav.setAttribute("role", "navigation");
    nav.className = "uc-switcher";
    nav.setAttribute("aria-label", "Project sites");
    SITES.forEach(function (site) {
      var a = document.createElement("a");
      a.textContent = site[0];
      a.href = new URL(site[1], base).href;
      if (site[0] === current) a.setAttribute("aria-current", "page");
      nav.appendChild(a);
    });
    return nav;
  }

  var REPOSITORY = "https://github.com/sachsmc/uc-dag";
  function githubLink(url) {
    var a = document.createElement("a");
    a.className = "uc-icon-link";
    a.href = url || REPOSITORY;
    a.title = "Source code on GitHub";
    a.setAttribute("aria-label", "Source code on GitHub");
    a.innerHTML = ICONS.github;
    return a;
  }

  apply();
  if (media) {
    var onChange = function () { if (stored() === "auto") apply(); };
    if (media.addEventListener) media.addEventListener("change", onChange);
    else if (media.addListener) media.addListener(onChange);
  }
  // A choice made in another tab, or in the API reference's navigation frame.
  window.addEventListener("storage", function (e) { if (e.key === KEY || e.key === null) apply(); });

  window.UCTheme = {
    get: stored, set: set, apply: apply, resolve: resolve,
    toggle: toggle, switcher: switcher, githubLink: githubLink,
    icons: ICONS, repository: REPOSITORY
  };
})();
