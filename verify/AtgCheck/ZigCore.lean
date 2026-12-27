import AtgCheck.ZigAlignment
import AtgCheck.ZigSize
import AtgCheck.ZigDecode
import AtgCheck.ZigPermutation
import AtgCheck.ZigMask
import AtgCheck.ZigGroup
import AtgCheck.ZigSignExterior
import AtgCheck.ZigGcd
import AtgCheck.ZigMultinomial
import AtgCheck.ZigSubsetOrder
import AtgCheck.ZigNextSubset
import AtgCheck.ZigRationalOrder
import AtgCheck.ZigDyadToRational
import AtgCheck.ZigScalarRoundTrips
import AtgCheck.ZigRoundTransfer
import AtgCheck.ZigFamilies
import AtgCheck.ZigMatrices
import AtgCheck.ZigTensorPairedTable

/-! Public interface for the first source-level kernels. The fresh
Zig output supplies only the token traces. Its proof obligations
use these definitions and universal execution theorems. -/
namespace AtgCheck.Zig

def Aliases (standard arithmetic : Tokens) : Prop :=
  standard = Tokens.stdAlias ∧ arithmetic = Tokens.mathAlias

theorem aligned_claim {Γ : Ctx} {r : Ty} {program : Fn Γ r} {claim : Fn Γ r → Prop}
    {source : Tokens} (h : Aligned source program claim) : claim program := h.2.2

theorem aligned_prototype {Γ : Ctx} {r : Ty} {program : Fn Γ r} {claim : Fn Γ r → Prop}
    {source : Tokens} (h : Aligned source program claim) :
    program.tokens = source ∧ (Γ.map Prod.fst).Nodup :=
  ⟨h.1,separate_names ((Bool.and_eq_true _ _).mp h.2.1).1⟩

theorem same_input_names {Γ : Ctx} {r t u : Ty} {program : Fn Γ r}
    {claim : Fn Γ r → Prop} {source : Tokens} (h : Aligned source program claim)
    (i : Ref Γ t) (j : Ref Γ u) (e : i.name = j.name) : t = u ∧ HEq i j :=
  i.unique j ((Bool.and_eq_true _ _).mp h.2.1).1 e

end AtgCheck.Zig
