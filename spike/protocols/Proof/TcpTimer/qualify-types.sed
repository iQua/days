# The TransitionState.image field shadows the image module for later fields.
/^structure scalar[.]TransitionState where$/,/^$/s/(image[.](SwitchState|NodeDescriptor|PacketDescriptor))/RustTcpTimer.\1/g
