// A shared navigation bar for the book and the API reference. Links are resolved
// against this script's own URL, so they work under a GitHub Pages project subpath too.
(() => {
  const script = document.currentScript;
  if (!script) return;
  const root = new URL("./", script.src);
  const addNavigation = () => {
    if (document.getElementById("project-navigation")) return;
    if (location.pathname.startsWith(new URL("docs/", root).pathname)) document.body.classList.add("uc-api");
    const nav = document.createElement("nav");
    nav.id = "project-navigation";
    nav.setAttribute("aria-label", "Project documentation");
    for (const [label, path] of [
      ["Unrelated confounding · Lean 4", ""], ["Reading guide", "guide/"],
      ["Scope", "scope/"], ["API", "docs/"], ["Resources", "resources/"]
    ]) {
      const link = document.createElement("a");
      link.textContent = label;
      link.href = new URL(path, root).href;
      nav.append(link);
    }
    document.body.prepend(nav);
    const measure = () => document.body.style.setProperty("--project-navigation-height", `${nav.getBoundingClientRect().height}px`);
    measure();
    new ResizeObserver(measure).observe(nav);
  };
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", addNavigation);
  else addNavigation();
})();
