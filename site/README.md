# Website: shared design and assembly

The project website at <https://sachsmc.github.io/uc-dag/> has three parts:

| Path | Contents | Source |
|---|---|---|
| `/` | The overview page, rendered from the top-level `README.md` | `site/build-pages.mjs` |
| `/r/` | The pkgdown site of the R package `ucbinary` | `r-pkg/docs/` (local preview copy; CI builds from source) |
| `/lean/` | The Lean book (Verso) and its API reference (doc-gen4) | `lean/_site/` (built by `lean/build-web.sh`) |

All three use one design: the same colours, fonts, top bar and light / dark / auto control. It is defined once, in `site/theme/`.

## The theme (`site/theme/`)

| File | Role |
|---|---|
| `tokens.css` | The design tokens: colours for light and dark mode, fonts, sizes. It also has the shared widgets: the top bar, the site switcher and the colour-mode control. |
| `theme.js` | The colour-mode logic and the widgets (`window.UCTheme`). |
| `theme-init.js` | A one-line script, inlined at the top of every page, that sets the colour mode before the first paint. |
| `pkgdown.css`, `pkgdown.js` | Map pkgdown's Bootstrap 5 styles onto the tokens and add the widgets to the pkgdown navbar. |
| `landing.css` | Styles for the overview page. |

The Lean book's mapping lives with the Lean sources, in `lean/site-assets/navigation.css` and `navigation.js`.

**Colour mode.** The choice is stored in `localStorage["theme"]` as `light`, `dark` or `auto`. pkgdown's own light switch uses the same key and values. All three sites are served from one origin, so one choice applies everywhere. `auto` follows the system setting. The resolved mode is written to both `data-theme` (Verso, doc-gen4) and `data-bs-theme` (Bootstrap) on `<html>`. Without JavaScript the pages follow the system setting.

## Changing the design

1. Edit the files in `site/theme/`.
2. Run `node site/sync-theme.mjs`. pkgdown only sees files under `r-pkg/`, so this copies the theme into `r-pkg/pkgdown/extra.css` and `extra.js`. Do not edit those two files by hand; CI checks that they are in sync (`node site/sync-theme.mjs --check`).
3. Rebuild the pkgdown site (`Rscript -e 'pkgdown::build_site()'` in `r-pkg/`) and commit `r-pkg/docs/`.
4. The Lean book picks up the theme when `lean/build-web.sh` assembles it. No copy step is needed.

## Building and previewing the whole site

```bash
cd lean && ./build-web.sh && cd ..      # Lean book → lean/_site/ (needs Lean and Node 18+)
node site/build-pages.mjs --serve       # assemble _pages/ and preview it at http://127.0.0.1:8100/
```

`build-pages.mjs` needs `pandoc` on `PATH` (or set `PANDOC`). `.github/workflows/pages.yml` assembles the checked pkgdown artifact and the Lean book and deploys `_pages/` to GitHub Pages.
