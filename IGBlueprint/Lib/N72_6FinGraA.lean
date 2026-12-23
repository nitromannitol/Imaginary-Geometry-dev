import IGBlueprint.Lib.N64_8FinGrw

/-!
# Node 72.6, `GraphStep`: the traversal of a disk by the lift of any radial path

`Trg` is `N64_8Fin.Tra` with the radial path `r`, its lift `X` and the point `u` as data, so that it serves for a radial path which is not the target path of a
field in the half-plane. The definitions and `trg_growth` repeat `N64_8FinDefs` and `N64_8FinGrw` word for word; `Frame.box` was general already.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Gra

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N64_8Fin
open IGBlueprint.Lib.N57_2Fin (Kap liftC)

/-- A traversal of the disk `C` by the lift `X` of the radial path `r`. -/
structure Trg where
  u : ℂ
  r : Radial
  X : Curve
  C : Chamber
  F : SphereMap

namespace Trg

def a (j : Trg) := j.C.first j.X
def b (j : Trg) := j.C.last j.X

def time (j : Trg) (r : ℝ≥0) := j.a + (j.b-j.a)*((r:ℝ)/(1+r))
def P (j : Trg) := coverIn j.u
def image (j : Trg) := j.P '' j.C.U

def V (j : Trg) (t : ℝ) :=
  activeRegion j.C.U j.C.leave (j.X.part j.a t).trace

def D (j : Trg) (t : ℝ) :=
  activeRegion half (pt j.u) (j.P '' (j.X.part 0 t).trace)

def survives (j : Trg) :=
  let I := Ico j.a j.b
  (∀ t ∈ I, j.P '' j.V t = j.D t ∩ j.image) ∧
    j.P '' (⋂ t ∈ I, j.V t) = (⋂ t ∈ I, j.D t) ∩ j.image

def raw (j : Trg) : HalfPath :=
  let G := InverseOn j.F (closure half)
  ⟨fun r => value (G (j.X.run (j.time r)))⟩

def atGlobal (j : Trg) (r s : ℝ≥0) :=
  (j.X.part 0 (j.time r)).map (coverDisk j.u) = (j.r).arc s

def radialTime (j : Trg) (r : ℝ≥0) := Classical.epsilon (j.atGlobal r)
def cap (j : Trg) := j.raw.cap

def fromH (j : Trg) (r : ℝ≥0) := j.F ∘ j.raw.f r
def fromD (j : Trg) (r : ℝ≥0) :=
  diskToHalf j.u ∘ atInfinity ((j.r).inv (j.radialTime r))

def inclusion (j : Trg) (r : ℝ≥0) (G : SphereMap) :=
  ContinuousOn G (closure half) ∧ MapsTo G (closure half) (closure disc) ∧
    MapsTo G half disc ∧ DifferentiableOn ℂ (localCoord G) H ∧
    EqOn (j.fromD r ∘ G) (j.P ∘ j.fromH r) (closure half)

def inc (j : Trg) (r : ℝ≥0) := Classical.epsilon (j.inclusion r)

def accessible (j : Trg) (r : ℝ≥0) (w : ℝ) :=
  let G := j.inc r
  let a := j.fromH r
  j.inclusion r G ∧ InjOn (fun x => (a x,G x)) (closure half) ∧
  ChordChart a (j.V (j.time r)) (a (pt 0)) j.C.leave ∧
    {x ∈ closure half | a x = j.C.leave} = {pole} ∧
    a (realPt w) = j.X.run (j.time r) ∧
    G (realPt w) = cpt ((j.r).W (j.radialTime r)) ∧
    ∃ A : Curve, A.start = realPt w ∧ A.finish = pole ∧ A.trace ⊆ closure half ∧
      A.map a = j.X.part (j.time r) j.b

def growth (j : Trg) :=
  j.a < j.b ∧ j.C.covered j.X ∧ j.survives ∧
  j.raw.valid ∧ StrictMono j.cap ∧ Continuous j.cap ∧ Function.Surjective j.cap ∧
  StrictMono j.radialTime ∧ Continuous j.radialTime ∧
  (∀ r, ∃! s, j.atGlobal r s) ∧
  ∃ W, Continuous W ∧ j.raw.driven W ∧ ∀ r,
    j.raw.hydro r (j.cap r) (j.raw.f r) ∧ j.accessible r (W r)

end Trg

/-- **The traversal of a disk**. -/
theorem trg_growth {u : ℂ} {r : Radial} {X : Curve} {Z : BankPair} (f : N64_8Fin.Frame u r X Z) {C : Chamber} {F : SphereMap} (hC : C ∈ Z.disks)
    (hF : StripChart F C.U C.enter C.leave) : (Trg.mk u r X C F).growth := by
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap f.whole f.gen
  have hcov := (f.band.2.2.2.2.2.1.1 C hC).2
  have h := f.box hC k hF
  set j := Trg.mk u r X C F with hj
  have hXb : X.run (C.last X) = C.leave := N47_2Fin.first_run hcov.2.1
  have hv' := h.raw_valid
  have htime : ∀ ρ, j.time ρ = tm (C.first X) (C.last X) ρ := fun _ => rfl
  have hraw : j.raw = raw F X.run (C.first X) (C.last X) := rfl
  -- the radial time
  have hs : ∀ ρ, κ (ki κ (tm (C.first X) (C.last X) ρ)) = tm (C.first X) (C.last X) ρ := fun ρ => by
    have := tm_mem h.hab ρ
    exact k_ki k ⟨h.ha.trans this.1, this.2.trans_le h.hb⟩
  have hat : ∀ ρ, j.atGlobal ρ (ki κ (tm (C.first X) (C.last X) ρ)) := fun ρ => by
    show (X.part 0 (tm (C.first X) (C.last X) ρ)).map (coverDisk u) = _
    rw [← hs ρ, f.lift, arc_eq f.whole f.gen f.start k, ki_eq k]
  have huq : ∀ ρ s, j.atGlobal ρ s → s = ki κ (tm (C.first X) (C.last X) ρ) := fun ρ s h1 =>
    arc_inj f.whole f.gen (h1.symm.trans (hat ρ))
  have hrt : j.radialTime = fun ρ => ki κ (tm (C.first X) (C.last X) ρ) := funext fun ρ =>
    huq ρ _ (Classical.epsilon_spec (p := j.atGlobal ρ) ⟨_, hat ρ⟩)
  -- the first clause of `survives`
  have hsv : ∀ t ∈ Ico (C.first X) (C.last X), j.P '' j.V t = j.D t ∩ j.image := fun t ht => by
    obtain ⟨s, rfl⟩ := h.time_of k ht
    have h1 := h.survive k ht
    have h2 : κ s ≤ 1 := (k.lt s).le
    show coverIn u '' activeRegion C.U C.leave (X.part (C.first X) (κ s)).trace =
      activeRegion half (pt u) (coverIn u '' (X.part 0 (κ s)).trace) ∩ coverIn u '' C.U
    rw [N15_1.trace_part X h.ha ht.1 h2, N15_1.trace_part X le_rfl (kap_nonneg k s) h2, ← hXb]
    exact h1
  have hVU : ∀ t, j.V t ⊆ C.U := fun t => by
    show activeRegion C.U C.leave _ ⊆ C.U
    unfold activeRegion
    split_ifs
    · exact empty_subset _
    · exact fun x hx => hx.1.1
  obtain ⟨hdc, hdd⟩ := h.driven k
  refine ⟨h.hab, hcov, ⟨hsv, ?_⟩, hv', h.cap_strict k, h.cap_cont, h.cap_surj k, ?_, ?_, fun ρ => ⟨_, hat ρ, huq ρ⟩,
    Box.Wt F X.run (C.first X) (C.last X), hdc, hdd, fun ρ => ⟨h.hydro ρ, ?_⟩⟩
  · -- the second clause of `survives`
    have hne : (C.first X) ∈ Ico (C.first X) (C.last X) := ⟨le_rfl, h.hab⟩
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := fun t ht => mem_iInter₂.1 hx t ht
      have h1 := fun t ht => (hsv t ht).subset ⟨x, hx' t ht, rfl⟩
      exact ⟨mem_iInter₂.2 fun t ht => (h1 t ht).1, (h1 _ hne).2⟩
    · rintro ⟨hy, x, hx, rfl⟩
      refine ⟨x, mem_iInter₂.2 fun t ht => ?_, rfl⟩
      obtain ⟨x', hx', e⟩ := (hsv t ht).superset ⟨mem_iInter₂.1 hy t ht, x, hx, rfl⟩
      rwa [h.injU (hVU t hx') hx e] at hx'
  · rw [hrt]; intro ρ σ hρσ
    show ki κ _ < ki κ _
    rw [← k.mono.lt_iff_lt, hs, hs]; exact tm_strict h.hab hρσ
  · rw [hrt]
    exact (ki_cont k).comp_continuous tm_cont fun ρ => ⟨h.ha.trans (tm_mem h.hab ρ).1, (tm_mem h.hab ρ).2.trans_le h.hb⟩
  · -- the accessible point
    have hrρ : j.radialTime ρ = ki κ (tm (C.first X) (C.last X) ρ) := congrFun hrt ρ
    have e : j.inclusion ρ = Incl u r F (raw F X.run (C.first X) (C.last X)) ρ (ki κ (tm (C.first X) (C.last X) ρ)) := by
      funext G; unfold Trg.inclusion Trg.fromD; rw [hrρ]; rfl
    have hG : j.inclusion ρ (j.inc ρ) := by
      have h2 : ∃ G, j.inclusion ρ G := by rw [e]; exact ⟨_, h.incl k (hs ρ)⟩
      exact Classical.epsilon_spec h2
    have hG' : Incl u r F (raw F X.run (C.first X) (C.last X)) ρ (ki κ (tm (C.first X) (C.last X) ρ)) (j.inc ρ) := by rw [← e]; exact hG
    have h1 := h.acc k rfl (hs ρ) hG'
    rw [hXb] at h1
    refine ⟨hG, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, ?_, h1.2.2.2.2.2⟩
    rw [hrρ]; exact h1.2.2.2.2.1

end IGBlueprint.Lib.N72_6Fin.Gra
