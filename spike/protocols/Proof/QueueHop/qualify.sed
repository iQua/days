# The image parameter shadows the module in the generated return and element types.
/^def validate[.]link$/,/^$/s/([ (])image[.]([A-Z])/\1RustQueueHop.image.\2/g
/^def validate[.]flow$/,/^$/s/([ (])image[.]([A-Z])/\1RustQueueHop.image.\2/g
/^def certificate_capture[.]witnesses[.]hop$/,/^$/s/([ (])image[.]([A-Z])/\1RustQueueHop.image.\2/g
