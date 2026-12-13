//! The unmodified MSL file is the production library, including its source
//! digest. Splice only the observed copy, once at library creation. Pin each
//! insertion to one semantic operation and fail closed if a site moves.
use super::MetalError;

pub(super) fn observed(mut source: String) -> Result<String, MetalError> {
    for (site, addition) in [
        (
            "inline bool source_queue_insert(",
            include_str!("viz.metal"),
        ),
        (
            "bool control = DAYS_MECHANISMS && roce_control_kind(record[PK_KIND]);",
            "viz_enqueue(viz_owner(error, node, params), record[PK_SIZE]);",
        ),
        (
            "stream_state[batch] = written + 1;",
            "viz_owner(error, node, params).messages += 1;",
        ),
        (
            "remote_meta[base + 3] = index + 1;",
            "viz_owner(error, node, params).messages += 1;",
        ),
        (
            "frame[PK_META_2] = pause;",
            "viz_command(error, node, params, scheduler_state, ingress, pause);",
        ),
        (
            "if (DAYS_MECHANISMS && resume_ingress != NONE && !emit_pfc_frame(",
            "viz_service(viz_owner(error, node, params), event[E_TIME], departure_time, selected[PK_SIZE]);",
        ),
        (
            "event[PK_KIND] |= PK_ECN_FLAG;",
            "viz_owner(error, node, params).marks += 1;",
        ),
        (
            "queue_meta[queue_base + 4] = queued_bytes + event[PK_SIZE];",
            "viz_enqueue(viz_owner(error, node, params), event[PK_SIZE]);",
        ),
        (
            "lp_state[state + L_ERROR_DEMAND] = 0;",
            "viz_reset(lp_state, node, params, control);",
        ),
        (
            "kernel void days_round_finalize(",
            include_str!("reduce.metal"),
        ),
        (
            "// T24: the host omits the sweep only for streams + Summary.",
            "threadgroup ulong2 partial[32];\n    viz_finalize(lp_state, params, control, scheduler, lane, partial);",
        ),
    ] {
        let index = unique(&source, site)?;
        source.insert_str(index, &format!("{addition}\n    "));
    }
    let args = "const device ulong *lp_state [[buffer(18)]],\n    const device ulong *stream_state [[buffer(25)]],\n    uint lane [[thread_index_in_threadgroup]]";
    let start = unique(&source, "kernel void days_round_finalize(")?;
    let index = start + unique(&source[start..], args)?;
    source.replace_range(
        index..index + "const ".len(),
        "const device ulong *scheduler [[buffer(27)]],\n    ",
    );
    Ok(source)
}

fn unique(source: &str, site: &str) -> Result<usize, MetalError> {
    let mut matches = source.match_indices(site);
    match (matches.next(), matches.next()) {
        (Some((index, _)), None) => Ok(index),
        _ => Err(MetalError::Unavailable(format!(
            "observed Metal site missing or ambiguous: {site}"
        ))),
    }
}
