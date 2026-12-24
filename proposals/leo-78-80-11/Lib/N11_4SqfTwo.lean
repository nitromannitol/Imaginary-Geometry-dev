import IGBlueprint.Lib.N11_4SqfReg
import IGBlueprint.Lib.N11_4SqfWrd
import IGBlueprint.Lib.N11_4RnoTim

/-! # Node 11.4, the middle of a walk, `RecStep`: two states with the same records

`Two`: two states which look the same to the reference, with their last chords. `two_of`: this holds for the chains. `Two.region`, `Two.chart`: one domain, one chart. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqb IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z z' : Pt}

structure Two (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z z' : Pt) (γ γ' : Fin 3 → ℂ → Sph) (d d' : ChordData) : Prop where
  r : Ready Φ N₀ B₀ z
  r' : Ready Φ N₀ B₀ z'
  i : z.μ ≠ .idle
  i' : z'.μ ≠ .idle
  rf : z.rf Φ = z'.rf Φ
  act : ∀ j, Act j z ↔ Act j z'
  gate : ∀ j, Act j z → EqOn (γ j) (γ' j) long
  l : Lst Φ z γ d
  l' : Lst Φ z' γ' d'

theorem Two.symm {γ γ' : Fin 3 → ℂ → Sph} {d d' : ChordData} (h : Two Φ N₀ B₀ z z' γ γ' d d') : Two Φ N₀ B₀ z' z γ' γ d' d :=
  ⟨h.r', h.r, h.i', h.i, h.rf.symm, fun j => (h.act j).symm, fun j hj => (h.gate j ((h.act j).2 hj)).symm, h.l', h.l⟩

theorem Two.region {γ γ' : Fin 3 → ℂ → Sph} {d d' : ChordData} (h : Two Φ N₀ B₀ z z' γ γ' d d') : d.region = d'.region :=
  (sub_region h.r h.i h.r' h.i' h.rf (fun j => (h.act j).2) (fun j hj _ => h.gate j hj) h.l h.l').antisymm
    (sub_region h.r' h.i' h.r h.i h.rf.symm (fun j => (h.act j).1) (fun j hj _ => h.symm.gate j hj) h.l' h.l)

theorem Two.launch {γ γ' : Fin 3 → ℂ → Sph} {d d' : ChordData} (h : Two Φ N₀ B₀ z z' γ γ' d d') : z.d.launch = z'.d.launch := by
  have h4 : z.m = z'.m := congrArg (fun r => r.2) h.rf
  rw [← (P_eq h.r h.i).2, ← (P_eq h.r' h.i').2, h4]

theorem pt0_not : pt 0 ∉ half := N7_3Fin.realPt_zero ▸ Stp.real_not 0

theorem pole_cl : pole ∈ closure half := N4_5.pole_mem_closure_half

/-- The launch point is one access. -/
theorem Lst.lau_one {γ : Fin 3 → ℂ → Sph} {d : ChordData} (l : Lst Φ z γ d) {p : Sph} (hp : p ∈ closure half) (h : d.f p = d.launch) : p = pt 0 := by
  have hn : p ∉ half := fun k => pt0_not (N11_4Rno.bd_region l.cl.good (N7_3Fin.realPt_zero ▸ Stp.real_cl 0) (show d.launch ∈ d.region from h ▸ ⟨p, k, rfl⟩))
  induction p using OnePoint.rec with
  | infty =>
    have h1 : d.f pole = γ 2 ⟨4, 1/2⟩ := l.goal
    have h2 : d.f (pt 0) = γ 2 ⟨4, 1/2⟩ := h.symm.trans h1
    exact l.cl.tu (γ 2) ⟨2, act_two z, rfl⟩ _ hp _ (N7_3Fin.realPt_zero ▸ Stp.real_cl 0) h1 h2
  | coe w =>
    have h2 : 0 ≤ w.im := N10_8Fin.mem_closed.1 hp
    have h3 : ¬ 0 < w.im := fun k => hn ⟨w, k, rfl⟩
    have e : (w : Sph) = realPt w.re := congrArg pt (Complex.ext rfl (by simpa using le_antisymm (not_lt.1 h3) h2))
    rw [e] at h ⊢
    rw [l.lau _ h, N7_3Fin.realPt_zero]

theorem Lst.goal_one {γ : Fin 3 → ℂ → Sph} {d : ChordData} (l : Lst Φ z γ d) {p : Sph} (hp : p ∈ closure half) (h : d.f p = d.goal) : p = pole :=
  l.cl.tu (γ 2) ⟨2, act_two z, rfl⟩ _ hp _ pole_cl (h.trans l.goal) l.goal

/-- **One chart.** -/
theorem Two.chart {γ γ' : Fin 3 → ℂ → Sph} {d d' : ChordData} (h : Two Φ N₀ B₀ z z' γ γ' d d') : EqOn d.f d'.f (closure half) := by
  have c1 := h.gate 2 (act_two z) (rect_sub_long N11_4.rCenter_rect)
  have c2 := h.gate 2 (act_two z) tip_long
  refine chart_eq h.l.cl.good h.l'.cl.good h.region ?_ ?_ (fun p hp e => h.l'.lau_one hp e) (fun p hp e => h.l'.goal_one hp e) h.l.chart ?_
  · rw [h.l.cl.lau, h.l'.cl.lau, h.launch]
  · rw [h.l.goal, h.l'.goal, c2]
  · rw [c1]; exact h.l'.chart

/-! ### The chains -/

section chain
variable {N : ℕ} {B δ H : ℝ} {g : Fin 3 → Key × Key → ℂ → Sph} {E : Fin 3 → Pt → Comparison 1}

theorem row_lau {γ : Fin 3 → ℂ → Sph} {F : Fin 3 → Comparison 1} (r : Row3 N B δ z γ F) (h : ∀ v : ℝ, z.d.f (realPt v) = z.d.launch → v = 0) :
    ∀ v : ℝ, (F 2).alt.d.f (realPt v) = (F 2).alt.d.launch → v = 0 := by
  have st : ∀ j, Act j z → (∀ v : ℝ, (F j).before.d.f (realPt v) = (F j).before.d.launch → v = 0) →
      ∀ v : ℝ, (F j).alt.d.f (realPt v) = (F j).alt.d.launch → v = 0 := fun j hj =>
    (stp (r.valid j hj) (r.shut j hj)).lau_uniq (r.shut j hj).launch
  refine st 2 (act_two z) ?_
  rw [← r.next₁]
  refine st 1 (act_one z) ?_
  by_cases hf : z.μ = .fresh
  · rw [← r.next₀ hf]
    refine st 0 (fun _ => hf) ?_
    rw [r.dom_fresh hf]; exact h
  · rw [r.dom_else hf]; exact h

theorem lst_of (hg : Gates Φ N₀ B₀ δ H g) (c : N11_4Scw.Chain Φ N₀ B₀ N B δ g E) (he : EdgeAt Φ N₀ B₀ N B δ H) (ho : OnceAt Φ N₀ B₀ N B δ H)
    (hz : Rdy Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : Lst Φ z (fun j => g j (key Φ z)) (E 2 z).alt.d where
  cl := last hz.1.good (c.row hz) (hg.cut hz)
  center := (c.shut z hz 2 (act_two z)).center
  goal := (c.shut z hz 2 (act_two z)).cap rfl
  chart := (c.canon z hz 2 (act_two z)).chart
  word := (c.canon z hz 2 (act_two z)).word
  edge := he g E hg c z hz hi
  lau := row_lau (c.row hz) (ho z hz hi)
  closed j hj := (Stp.longK.image_of_continuousOn (hg.fit z hz j hj).cuts.cont).isClosed
  dis j j' hj hj' h := (hg.apart z hz j j' hj hj' h).disj
  offL j hj := (hg.fit z hz j hj).cuts.launch
  offM j hj := (hg.fit z hz j hj).cuts.marks

/-- States with the same records are of the same kind. -/
theorem fresh_iff (hg : Gates Φ N₀ B₀ δ H g) (hz : Rdy Φ N₀ B₀ z) (hz' : Rdy Φ N₀ B₀ z') (h : z.rf Φ = z'.rf Φ) (hf : z.μ = .fresh) : z'.μ = .fresh := by
  by_contra k
  obtain ⟨h1, h2, -⟩ := hz.1.fresh hf
  have h3 : z.u.1 = z'.u.1 := congrArg (fun r => r.1.2) h
  have h4 : z.m = z'.m := congrArg (fun r => r.2) h
  exact hg.moved z' hz' k h1 (by rw [← h4, ← h3]; exact h2)

theorem two_of (hg : Gates Φ N₀ B₀ δ H g) (c : N11_4Scw.Chain Φ N₀ B₀ N B δ g E) (he : EdgeAt Φ N₀ B₀ N B δ H) (ho : OnceAt Φ N₀ B₀ N B δ H)
    (hz : Rdy Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hz' : Rdy Φ N₀ B₀ z') (hi' : z'.μ ≠ .idle) (h : z.rf Φ = z'.rf Φ) :
    Two Φ N₀ B₀ z z' (fun j => g j (key Φ z)) (fun j => g j (key Φ z')) (E 2 z).alt.d (E 2 z').alt.d := by
  have ha : ∀ j, Act j z ↔ Act j z' := fun j =>
    ⟨fun k e => fresh_iff hg hz hz' h (k e), fun k e => fresh_iff hg hz' hz h.symm (k e)⟩
  exact ⟨hz.1, hz'.1, hi, hi', h, ha, fun j hj => hg.known z z' hz hz' h j hj ((ha j).1 hj), lst_of hg c he ho hz hi, lst_of hg c he ho hz' hi'⟩

end chain

end IGBlueprint.Lib.N11_4Sqf
