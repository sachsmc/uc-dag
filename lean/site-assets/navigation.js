// The top bar of the Lean book and its API reference: the book's own sections on the
// left; the switcher between the overview page, the R package and the Lean book, the
// GitHub link and the light / dark / auto control on the right (the same widgets as on
// the other two sites, from ../site/theme/theme.js, which scripts/assemble-web.mjs
// prepends to this file). Links are resolved against this script's own URL, so they work
// under any deployment path; the overview page is the parent directory of the book.
(() => {
  const script = document.currentScript;
  if (!script) return;
  const root = new URL("./", script.src);
  const overview = new URL("../", root);
  const sections = [["Reading guide", "guide/"], ["Scope", "scope/"], ["API", "docs/"], ["Resources", "resources/"]];
  const addNavigation = () => {
    if (document.getElementById("project-navigation")) return;
    const here = location.pathname;
    if (here.startsWith(new URL("docs/", root).pathname)) document.body.classList.add("uc-api");
    const nav = document.createElement("nav");
    nav.id = "project-navigation";
    nav.className = "uc-topbar";
    nav.setAttribute("aria-label", "Lean book");

    const brand = document.createElement("a");
    brand.className = "uc-brand";
    brand.href = root.href;
    brand.innerHTML = "UCConstraints <small>Lean 4</small>";
    nav.append(brand);

    const local = document.createElement("div");
    local.className = "uc-local";
    for (const [label, path] of sections) {
      const link = document.createElement("a");
      link.textContent = label;
      link.href = new URL(path, root).href;
      if (here.startsWith(new URL(path, root).pathname)) link.setAttribute("aria-current", "page");
      local.append(link);
    }
    nav.append(local);

    if (window.UCTheme) {
      const tools = document.createElement("div");
      tools.className = "uc-tools";
      tools.append(UCTheme.switcher(overview, "Lean book"), UCTheme.githubLink(), UCTheme.toggle());
      nav.append(tools);
    }
    document.body.prepend(nav);
    const measure = () => document.body.style.setProperty("--project-navigation-height", `${nav.getBoundingClientRect().height}px`);
    measure();
    new ResizeObserver(measure).observe(nav);
  };
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", addNavigation);
  else addNavigation();
})();
