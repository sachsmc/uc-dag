# Colours shared by all figures of the talk. One colour per model throughout.
pal <- list(iv = "#C56619", uc = "#008197", full = "#6B7280", ink = "#172D40", evans = "#5DADE2", truth = "#B4235A")

# The colour mixed with white: an opaque light version, so overlapping fills stay even.
tint <- function(col, amount) {
  v <- grDevices::col2rgb(col)[, 1]
  grDevices::rgb(t(255 - (255 - v) * amount), maxColorValue = 255)
}
