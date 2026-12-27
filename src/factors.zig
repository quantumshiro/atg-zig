//! Executable value graphs for Section 10, including every permitted
//! histogram and digit level of a finite six-point step.
pub const source = @import("factor_source.zig");
pub const search = @import("factor_search.zig");
pub const chain = @import("factor_chain.zig");
pub const lift = @import("factor_lift.zig");
pub const pad = @import("factor_pad.zig");
pub const boundary = @import("factor_boundary.zig");
pub const graph = @import("factor_graph.zig");
pub const fusion = @import("factor_fusion.zig");
pub const family = @import("factor_family.zig");
pub const batch = @import("factor_batch.zig");
pub const terminal = @import("factor_tasks.zig");
pub const trace = @import("factor_trace.zig");
pub const Graph = graph.Graph;
pub const View = graph.View;
pub const Limits = graph.Limits;
pub const fromLayout = graph.fromLayout;
pub const compile = fusion.compile;
pub const generate = family.generate;

test {
    _ = source;
    _ = chain;
    _ = search;
    _ = lift;
    _ = pad;
    _ = graph;
    _ = boundary;
    _ = fusion;
    _ = family;
    _ = trace;
    _ = terminal;
    _ = batch;
}
