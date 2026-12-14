# Earth imagery

Run `node fetch-earth.js` from `viz/viewer` after `npm ci`, with Chrome and `curl` installed.
The script checks SHA-256 pins on about 130 MiB of downloads, then uses
Playwright to prepare about 25 MiB of JPEG and PNG textures under the ignored
`earth-cache/`. The viewer serves them locally as `.bin` files. Reload the
page after fetching. Without the cache the globe uses Natural Earth vectors.

| Texture | Pixels | Source and licence |
| --- | --- | --- |
| `day.bin`, `region.bin` | 8192 × 4096 each | [Blue Marble Next Generation, July 2004](https://science.nasa.gov/earth/earth-observatory/blue-marble-next-generation/base-map/), global 2 km and 500 m tiles A1 and B1. Reto Stöckli, NASA Earth Observatory, public domain. The regional crop spans 130°W to 66°W and 22°N to 54°N. |
| `night.bin` | 8192 × 4096 | [Black Marble 2016, 3 km grayscale](https://science.nasa.gov/earth/earth-observatory/earth-at-night/maps/), NASA Earth Observatory, Suomi NPP VIIRS data from Miguel Román, NASA GSFC, public domain. |
| `clouds.bin` | 8192 × 4096 | [Daily Cloud Maps, 27 July 2022](https://github.com/matteason/daily-cloud-maps/releases/tag/2022-07-27), Matt Eason, [CC0 1.0](https://github.com/matteason/daily-cloud-maps#licence--attribution), using NOAA-20 VIIRS imagery from NASA Global Imagery Browse Services (GIBS), part of NASA EOSDIS. |
| `height.bin` | 4096 × 2048 | [Blue Marble topography](https://science.nasa.gov/earth/earth-observatory/blue-marble-next-generation/topography-bathymetry-maps/), Jesse Allen, NASA Earth Observatory, using the [public-domain GEBCO_08 Grid](https://www.gebco.net/data-products/gridded-bathymetry/terms-of-use), British Oceanographic Data Centre. |
| `mask.bin` | 4096 × 2048 | [Natural Earth](https://www.naturalearthdata.com/about/terms-of-use/) public-domain 1:10m land polygons rasterized from [world-atlas 2.0.2](https://github.com/topojson/world-atlas/tree/v2.0.2). |

See [NASA Earth imagery reuse](https://science.nasa.gov/earth/faq/).
These layers combine observations from different dates. No endorsement by
the data providers is implied.
