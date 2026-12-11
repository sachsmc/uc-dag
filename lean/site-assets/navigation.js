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

// Goal states larger than 20 kB are not inlined in the page (scripts/assemble-web.mjs):
// the page has a placeholder `<span class="tactic-state" data-uc-state="chunk#index">`, and
// the state itself is entry `index` of a gzip-compressed JSON array in `chunk`. A state is
// fetched the first time the reader hovers over, focuses or opens its tactic. Verso's own
// script (in the page) creates the tactic's popup when the page loads, so once the state
// has arrived the popup content is replaced, and if the tactic is pinned open the toggle's
// change event is fired again so that Verso adds hovers to the newly inserted tokens.
(() => {
  const chunks = new Map();
  const loadChunk = url => {
    if (!chunks.has(url)) {
      chunks.set(url, fetch(url).then(response => {
        if (!response.ok) throw new Error(`HTTP ${response.status}`);
        return response.arrayBuffer();
      }).then(async buffer => {
        const bytes = new Uint8Array(buffer);
        // Servers may or may not decode the .gz themselves; check the gzip magic number.
        const text = bytes[0] === 0x1f && bytes[1] === 0x8b
          ? await new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip"))).text()
          : new TextDecoder().decode(bytes);
        return JSON.parse(text);
      }));
      chunks.get(url).catch(() => chunks.delete(url));
    }
    return chunks.get(url);
  };
  const popupContent = state => {
    const content = document.createElement("span");
    const copy = state.cloneNode(true);
    copy.style.display = "block";
    content.append(copy);
    content.style.display = "block";
    content.className = "hl lean popup";
    return content;
  };
  const fill = async state => {
    if (state.dataset.ucLoaded) return;
    state.dataset.ucLoaded = "pending";
    const [file, index] = state.dataset.ucState.split("#");
    try {
      const chunk = await loadChunk(new URL(file, document.baseURI).href);
      const html = chunk[Number(index)];
      if (typeof html !== "string") throw new Error("missing entry");
      state.innerHTML = html;
      state.dataset.ucLoaded = "yes";
    } catch (error) {
      delete state.dataset.ucLoaded;
      state.innerHTML = '<span class="tactic-state-omitted">This goal state could not be loaded. ' +
        "Reload the page, or open the file in a Lean editor to see it.</span>";
      return;
    }
    const tactic = state.parentElement;
    if (tactic?._tippy) tactic._tippy.setContent(popupContent(state));
    const toggle = tactic?.querySelector(":scope > input.tactic-toggle");
    if (toggle?.checked) toggle.dispatchEvent(new Event("change"));
  };
  const stateOf = tactic => tactic?.querySelector(":scope > .tactic-state[data-uc-state]");
  const onTactic = event => {
    const state = stateOf(event.target.closest?.(".tactic"));
    if (state) fill(state);
  };
  document.addEventListener("pointerover", onTactic, { passive: true });
  document.addEventListener("focusin", onTactic);
  document.addEventListener("change", event => {
    if (event.target.matches?.("input.tactic-toggle") && event.target.checked) {
      const state = stateOf(event.target.parentElement);
      if (state) fill(state);
    }
  }, true);
})();
