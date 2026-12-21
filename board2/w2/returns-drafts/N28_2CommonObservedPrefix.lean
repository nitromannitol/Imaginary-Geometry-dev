import IGBlueprint.Lib.N4_6ObservedPrefix
import IGBlueprint.Lib.N4_6PhysicalClosed

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N2_8 N4_6ClockAlive

/-- For two actual restarted references, one common selected launch
graph and one common physical map give outgoing pieces past both
prescribed observation times. The closed zipping identities follow
from their already verified interior identities by continuity. -/
theorem common_observed_prefix {C : Cap} {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s)
    {N : Nest} (hN : N.valid) {L M : Launch} (hL : L.valid N) (hM : M.valid N)
    {a b a' b' : Stage}
    (ha : a.generated) (hb : b.generated) (ha' : a'.generated) (hb' : b'.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W) (ha'W : Continuous a'.W) (hb'W : Continuous b'.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0) (ha'0 : a'.W 0=0) (hb'0 : b'.W 0=0)
    (haS : SimpleStage a) (hbS : SimpleStage b)
    {t q : ℝ≥0} (ht0 : 0<t) (hq0 : 0<q) (ht : (t:ℝ≥0∞)<a.life) (hq : (q:ℝ≥0∞)<b.life)
    (hla : a'.life=a.life-t) (hlb : b'.life=b.life-q)
    (hshiftA : ∀ u : ℝ≥0,(u:ℝ≥0∞)<a'.life → a'.W u=a.W (t+u)-a.W t)
    (hshiftB : ∀ u : ℝ≥0,(u:ℝ≥0∞)<b'.life → b'.W u=b.W (q+u)-b.W q)
    {T Q : ℝ≥0} (hT0 : 0<T) (hQ0 : 0<Q) (hT : (T:ℝ≥0∞)<a'.life) (hQ : (Q:ℝ≥0∞)<b'.life)
    {P : SphereMap}
    (hPc : ContinuousOn P (closure (onSphere N.outer.inside)))
    (hPm : MapsTo P (closure (onSphere N.outer.inside)) (closure (onSphere C.inside)))
    (hEqA : EqOn (a.zipChart t∘L.embed) (A.f∘P) (onSphere N.outer.inside))
    (hEqB : EqOn (b.zipChart q∘M.embed) (B.f∘P) (onSphere N.outer.inside))
    (havoidA : ∀ u∈Icc 0 T,pt (a'.η u)∉L.embed '' N.inner.edge.trace)
    (havoidB : ∀ u∈Icc 0 Q,pt (b'.η u)∉M.embed '' N.inner.edge.trace)
    (hgraph : L.segment N a'.path=M.segment N b'.path) :
    ∃ d∈Icc (cl a (t+T)) 1,∃ e∈Icc (cl b (q+Q)) 1,
      a.path.run '' Icc (cl a t) d⊆A.neighborhood C ∧
      b.path.run '' Icc (cl b q) e⊆B.neighborhood C ∧
      A.piece C a.path (cl a t) d=B.piece C b.path (cl b q) e := by
  have hClose {D : BankView} (hD : D.good C v s) {X : Stage} (hX : X.generated)
      (hW : Continuous X.W) (h0 : X.W 0=0) {u : ℝ≥0} (hu0 : 0<u) (hu : (u:ℝ≥0∞)<X.life)
      {V : Launch} (hV : V.valid N)
      (hEq : EqOn (X.zipChart u∘V.embed) (D.f∘P) (onSphere N.outer.inside)) :
      EqOn (X.zipChart u∘V.embed) (D.f∘P) (closure (onSphere N.outer.inside)) := by
    have hc := (N4_6PostPhys.zipChart_geom hX hW h0 hu0 hu).1.comp hV.2.2.1
      (N4_6LaunchGeometry.embed_closed_half hV)
    have hd := hD.2.1.comp hPc hPm
    exact Set.EqOn.of_subset_closure (s:=onSphere N.outer.inside) hEq hc hd subset_closure subset_rfl
  obtain ⟨d,hd,hda,hpa⟩ := N4_6ObservedPrefix.observed_prefix hA hN hL ha ha' haW ha'W ha0 ha'0
    haS ht0 ht hla hshiftA hT0 hT hPc hPm (hClose hA ha haW ha0 ht0 ht hL hEqA) havoidA
  obtain ⟨e,he,heb,hpb⟩ := N4_6ObservedPrefix.observed_prefix hB hN hM hb hb' hbW hb'W hb0 hb'0
    hbS hq0 hq hlb hshiftB hQ0 hQ hPc hPm (hClose hB hb hbW hb0 hq0 hq hM hEqB) havoidB
  exact ⟨d,hd,e,he,hda,heb,hpa.symm.trans ((congrArg (fun c=>c.map P) hgraph).trans hpb)⟩

end IGBlueprint.Lib.N28_2
