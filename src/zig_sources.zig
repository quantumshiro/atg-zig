//! Build inputs for the source-level Lean checks. Each embed is tracked
//! by Zig's incremental cache. This module is used by the case generator.
pub const layout = @embedFile("layout.zig");
pub const exterior = @embedFile("exterior.zig");
pub const algebra = @embedFile("algebra.zig");
pub const combinatorics = @embedFile("combinatorics.zig");
pub const tensor = @embedFile("tensor.zig");
pub const matrix = @embedFile("matrix.zig");
