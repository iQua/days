import { refine } from './force.js'

self.onmessage = ({ data }) => {
  refine(data.graph, data.positions, (positions, final) => self.postMessage({ positions, final }))
}
