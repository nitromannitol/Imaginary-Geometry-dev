import IGBlueprint.Lib.N69_2FinBnkGlo

/-!
# Node 69.2, `BankStep`: two walks in two planes go on together

`MeetF`, `AheadF`: common pieces of a curve and of the image of a curve under a map `Ψ`. **`mov_go`**: a walk `A` and a walk `B` in two planes, related near the real point `y`
by `M`, which restart at a common time and agree until a later time where `A` is at `y`, go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real ComplexOrder

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open QuantumZipper (Hbar)

/-- The pieces which end at the times `t` and `v` are the same up to `Ψ`. -/
def MeetF (Ψ : SphereMap) (A B : Curve) (t v : ℝ) : Prop := ∃ a ∈ Ico (0 : ℝ) t, ∃ b ∈ Ico (0 : ℝ) v, A.part a t = (B.part b v).map Ψ

/-- The two curves are the same up to `Ψ` for some time after `t` and `v`. -/
def AheadF (Ψ : SphereMap) (A B : Curve) (t v : ℝ) : Prop := ∃ p ∈ Ioc t 1, ∃ q ∈ Ioc v 1, A.part t p = (B.part v q).map Ψ

variable {A B : Curve} {Ψ : SphereMap} {a b t v a₀ b₀ u e : ℝ}

/-- The change of clock between a curve and its image under `Ψ`. -/
abbrev Pcl (Ψ : SphereMap) (B : Curve) (φ : ℝ → ℝ) : Prop := Param (B.map Ψ) (fun s => Ψ (B.run s)) φ 0 1

theorem exists_pcl (gc : Continuous Ψ) (gi : Function.Injective Ψ) (hB : B.Simple) : ∃ φ, Pcl Ψ B φ := by
  refine map_param (N67_1Fin.simple_map hB gc gi) le_rfl zero_lt_one le_rfl gc.continuousOn gi.injOn hB ?_
  exact (N1_1.part_zero_one _).symm

theorem trF (gc : Continuous Ψ) (X : Curve) : (X.map Ψ).trace = Ψ '' X.trace :=
  N4_1.trace_map_compact (N4_1.isCompact_trace X) subset_rfl gc.continuousOn

theorem imF (gc : Continuous Ψ) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1) (hb : 0 ≤ b) (hbv : b ≤ v) (hv : v ≤ 1)
    (h : A.part a t = (B.part b v).map Ψ) : A.run '' Icc a t = Ψ '' (B.run '' Icc b v) := by
  rw [← N47_3Fin.trace_part A ha hat ht, ← N47_3Fin.trace_part B hb hbv hv, h, trF gc]

theorem Pcl.mem {B : Curve} {φ : ℝ → ℝ} (h : Pcl Ψ B φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ t ∈ Icc (0 : ℝ) 1 := by
  have h1 := Param.maps h ht.1 ht.2 le_rfl
  have h2 := Param.maps h le_rfl zero_le_one le_rfl
  rw [h.zero, h.one] at h2
  exact h2 ▸ mem_image_of_mem φ ht

theorem Pcl.memo {B : Curve} {φ : ℝ → ℝ} (h : Pcl Ψ B φ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : φ t ∈ Ioo (0 : ℝ) 1 := by
  have h0 := h.mono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  have h1 := h.mono ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2
  rw [h.zero] at h0; rw [h.one] at h1
  exact ⟨h0, h1⟩

/-- **Pieces of the image are images of pieces.** -/
theorem Pcl.part {B : Curve} {φ : ℝ → ℝ} (h : Pcl Ψ B φ) (gc : Continuous Ψ) (gi : Function.Injective Ψ) (hB : B.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (B.map Ψ).part (φ a) (φ b) = (B.part a b).map Ψ := by
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, hb⟩
  have hs := N67_1Fin.simple_map (arc_simple hB ha hab hb) gc gi
  rw [← N1_1.part_zero_one ((B.part a b).map Ψ)]
  have ht : ∀ X : Curve, (X.map Ψ).trace = Ψ '' X.trace := fun X =>
    N4_1.trace_map_compact (N4_1.isCompact_trace X) subset_rfl gc.continuousOn
  have h0 : ((B.part a b).map Ψ).run 0 = Ψ ((B.part a b).run 0) := by
    show ((B.part a b).map Ψ).start = _
    rw [N17_2Chart.map_eq (N4_1.isCompact_trace _) subset_rfl gc.continuousOn, N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
    exact congrArg Ψ (N17_2Chart.run_coe _ 0).symm
  refine arc_eq (N67_1Fin.simple_map hB gc gi) hs (h.mem ha').1 (h.mono ha' hb' hab) (h.mem hb').2 le_rfl zero_lt_one le_rfl ?_ ?_
  · rw [h.run a ha', h0]; exact congrArg Ψ (N47_3Fin.run_part_zero ..).symm
  · rw [← Param.image h ha hab.le hb]
    show _ = ((B.part a b).map Ψ).trace
    rw [ht, N47_3Fin.trace_part B ha hab.le hb, image_image]

theorem Pcl.ahead {φ : ℝ → ℝ} (h : Pcl Ψ B φ) (gc : Continuous Ψ) (gi : Function.Injective Ψ) (hB : B.Simple) (hv : v ∈ Ico (0 : ℝ) 1) (hA : Ahead A (B.map Ψ) t (φ v)) : AheadF Ψ A B t v := by
  obtain ⟨p, hp, q, hq, h1⟩ := hA
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  obtain ⟨q', hq', rfl⟩ := Param.surj h (t := q) ⟨(h.mem hv').1.trans hq.1.le, hq.2⟩
  have h2 : v < q' := (h.mono.lt_iff_lt hv' hq').1 hq.1
  exact ⟨p, hp, q', ⟨h2, hq'.2⟩, h1.trans (h.part gc gi hB hv.1 h2 hq'.2)⟩

variable {k : ℝ} {C : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {bA bB : Steps} {gA gB : HField} {r r' x y ρ p q : ℝ} {S S' : Curve} {σ : Side} {M : ℂ → ℂ} {η : ℂ → ℝ} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} {T T' : Set ℂ}

/-- The coordinate change has all properties used by the comparison. -/
theorem mov_crs (hM : Mov M η y ρ) (hA : Tip r σ T x fA θA) (hB : Tip r' σ T' (M x).re fB θB) (hx : (x : ℂ) ∈ ball (y : ℂ) ρ)
    (hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ T ↔ M z ∈ T') (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * ((M v).re - r')) :
    Crs σ fA fB M (zone fA y ρ) (N59_1Fin.trans (M ∘ fA) fB) := by
  have hO := mov_over hM hA hB hx hT
  have hL := hM.loc (ρ := ρ) hA.plate
  have h0U : (0 : ℂ) ∈ zone fA y ρ := zone_zero (by rw [hA.tip]; exact hx)
  refine ⟨loc_diff hL hB.plate hO, loc_inj hL hB.plate hO, mov_zero hM hA hB hx hT hr, ?_, fun z hz => loc_conj hL hB.plate hO hz, fun z hz h => trans_mem hO hz h,
    fun z hz h => ?_, fun z hz h => ?_, fun z hz h => loc_eq hL hB.plate hO hz h, fun w hw hwU => mov_ray hM hA hB hx hT hr hw hwU⟩
  · have := loc_deriv hL hB.plate hO (x := 0) (by rwa [Complex.ofReal_zero])
    rwa [Complex.ofReal_zero] at this
  · obtain ⟨i1, i2⟩ := loc_sign hL hB.plate hO hz
    rcases lt_trichotomy z.im 0 with h4 | h4 | h4
    · exact absurd (i2.1 h4) (by rw [h]; exact lt_irrefl _)
    · exact h4
    · exact absurd (i1.1 h4) (by rw [h]; exact lt_irrefl _)
  · by_contra hn
    exact absurd h (not_le.2 ((loc_sign hL hB.plate hO hz).2.2 (not_le.1 hn)))

theorem mov_field (hM : Mov M η y ρ) (hA : Plate fA θA) (hB : Plate fB θB) (hO : Over (M ∘ fA) fB (zone fA y ρ))
    (hg : restrictField (upWin (isOpen_ball (x := (y : ℂ)) (ε := ρ))) gA = coordField (upWin isOpen_ball) M η (chi k) gB) :
    restrictField (upWin (zone_open (y := y) (ρ := ρ) hA)) (coordField hWin fA θA (chi k) gA) =
      coordField (upWin (zone_open (y := y) (ρ := ρ) hA)) (N59_1Fin.trans (M ∘ fA) fB) (fun z => η (fA z) + θA z - θB (N59_1Fin.trans (M ∘ fA) fB z)) (chi k) (coordField hWin fB θB (chi k) gB) := by
  have hle : upWin (zone_open (y := y) (ρ := ρ) hA) ≤ hWin := fun z hz => hz.2
  have hm : MapsTo fA (points (upWin (zone_open (y := y) (ρ := ρ) hA))) (points (upWin (isOpen_ball (x := (y : ℂ)) (ε := ρ)))) :=
    fun z hz => ⟨zone_up hz.1 (H_sub hz.2), hA.up hz.2⟩
  have hH : points (upWin (zone_open (y := y) (ρ := ρ) hA)) ⊆ H := fun z hz => hz.2
  rw [← loc_field (hM.loc hA) hB hO (chi k) gB]
  have h1 : restrictField (upWin (zone_open (y := y) (ρ := ρ) hA)) (coordField hWin fA θA (chi k) gA) = coordField (upWin (zone_open (y := y) (ρ := ρ) hA)) fA θA (chi k) gA :=
    N21_2.restrictField_pullAdd (U := hWin) hle hA.hol hA.inj hA.up (continuousOn_const.mul hA.lift.1) gA
  rw [h1, ← N14_1.coordField_restrict_ambient (M := upWin (isOpen_ball (x := (y : ℂ)) (ε := ρ))) (fun z hz => hz.2) (chi k) (hA.hol.mono hH) (hA.inj.mono hH) hm
    (hA.lift.1.mono hH) gA, hg]
  exact N14_1.coordField_comp_on (U := hWin) (V := upWin (isOpen_ball (x := (y : ℂ)) (ε := ρ))) (W := upWin (zone_open (y := y) (ρ := ρ) hA)) (chi k)
    (hM.diff.mono fun z hz => hz.1) (hM.inj.mono fun z hz => hz.1) (fun z hz => hM.up z hz.1 hz.2) hM.lift.1 (hA.hol.mono hH) (hA.inj.mono hH) hm
    (hA.lift.1.mono hH) (fun z _ => rfl) (fun z _ => rfl) gB

/-- **Two walks in two planes which restart at a common time go on together.** -/
theorem mov_go (hk : 0 < k) (hC : Loaded k C G Q E) (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ico (0 : ℝ) t) (hb₀ : b₀ ∈ Ico (0 : ℝ) v) (hM : Mov M η y ρ) (gl : Glo M Ψ y ρ)
    (h : A.part a₀ t = (B.part b₀ v).map Ψ) (hy : A.run t = realPt y) {y' ρ' : ℝ} (hbd : ∀ z ∈ ball (y : ℂ) ρ, M z ∈ ball (y' : ℂ) ρ')
    (hg : restrictField (upWin (isOpen_ball (x := (y : ℂ)) (ε := ρ))) gA = coordField (upWin isOpen_ball) M η (chi k) gB)
    (hfar : ∀ z ∈ ball (y : ℂ) ρ, (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a₀) ∧ pt (M z) ∉ S'.trace ∧ pt (M z) ∉ B.run '' Icc 0 b₀)
    (hside : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - r) ∧ 0 < σ.sign * ((M w).re - r'))
    (hch : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → w ∈ bA.changes ∨ (M w).re ∈ bB.changes → w = y) (hu : u ∈ Ioc a₀ t) (he : e ∈ Ioc (0 : ℝ) v)
    (hue : A.part u t = (B.part e v).map Ψ) (hin : ∀ s ∈ Icc u t, ∃ z ∈ ball (y : ℂ) ρ, A.run s = pt z)
    (hcase : (u = t ∧ e = v) ∨ (y ∉ bA.changes ∧ (M y).re ∉ bB.changes)) (hq : q ∈ Ioc t 1) (hp : p ∈ Ioc v 1) (RA : Restart C k bA gA r S A σ u x q)
    (RB : Restart C k bB gB r' S' B σ e (M x).re p) : AheadF Ψ A B t v := by
  have gc := gl.cont
  have gi := gl.inj
  -- the image of the second curve
  obtain ⟨κ, hκ⟩ := exists_pcl gc gi hB
  have hB' := N67_1Fin.simple_map hB gc gi
  have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hb1 : b₀ ∈ Icc (0 : ℝ) 1 := ⟨hb₀.1, hb₀.2.le.trans hv.2.le⟩
  have he1 : e ∈ Icc (0 : ℝ) 1 := ⟨he.1.le, he.2.trans hv.2.le⟩
  have hp1 : p ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le.trans hp.1.le, hp.2⟩
  have hv' := hκ.memo hv
  have hb₀' : κ b₀ ∈ Ico 0 (κ v) := ⟨(hκ.mem hb1).1, hκ.mono hb1 hv1 hb₀.2⟩
  have hp' : κ p ∈ Ioc (κ v) 1 := ⟨hκ.mono hv1 hp1 hp.1, (hκ.mem hp1).2⟩
  have h' : A.part a₀ t = (B.map Ψ).part (κ b₀) (κ v) := h.trans (hκ.part gc gi hB hb₀.1 hb₀.2 hv.2.le).symm
  have hrun : A.run t = Ψ (B.run v) := by rw [← hκ.run v hv1]; exact (arc_run h').2
  have hu0 : 0 ≤ u := ha₀.1.trans hu.1.le
  have himg := imF gc hu0 hu.2 ht.2.le he.1.le he.2 hv.2.le hue
  have hut : A.run u = Ψ (B.run e) := by
    rcases he.2.eq_or_lt with h1 | h1
    · have h2 : (B.part e v).run 0 = B.run e := N47_3Fin.run_part_zero ..
      have h3 := congrArg Curve.trace hue
      have h4 : A.run u ∈ A.run '' Icc u t := mem_image_of_mem _ ⟨le_rfl, hu.2⟩
      rw [himg, h1, Icc_self, image_singleton, image_singleton, mem_singleton_iff] at h4
      rw [h1]; exact h4
    · have h2 : A.part u t = (B.map Ψ).part (κ e) (κ v) := hue.trans (hκ.part gc gi hB he.1.le h1 hv.2.le).symm
      rw [← hκ.run e he1]; exact (arc_run h2).1
  have hue' : A.part u t = (B.map Ψ).part (κ e) (κ v) := by
    rcases he.2.eq_or_lt with h1 | h1
    · have h4 : A.run t ∈ A.run '' Icc u t := mem_image_of_mem _ ⟨hu.2, le_rfl⟩
      rw [himg, h1, Icc_self, image_singleton, image_singleton, mem_singleton_iff] at h4
      have h5 : u = t := hA ⟨hu0, hu.2.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ (by rw [hut, h4, h1])
      rw [h5, h1]
      exact arc_point (by rw [hκ.run v hv1]; exact hrun)
    · exact hue.trans (hκ.part gc gi hB he.1.le h1 hv.2.le).symm
  have he0' : 0 < κ e := by have := hκ.mono ⟨le_rfl, zero_le_one⟩ he1 he.1; rwa [hκ.zero] at this
  obtain ⟨hbe', hpre⟩ := same_before hA hB' ha₀ ht.2.le hb₀' hv'.2.le h' hu ⟨he0', hκ.mono.monotoneOn he1 hv1 he.2⟩ hue'
  have hbe : b₀ < e := (hκ.mono.lt_iff_lt hb1 he1).1 hbe'
  have hpre' : A.part a₀ u = (B.part b₀ e).map Ψ := hpre.trans (hκ.part gc gi hB hb₀.1 hbe he1.2)
  have hin' : ∀ s ∈ Icc e v, ∃ z ∈ ball (y' : ℂ) ρ', B.run s = pt z := fun s hs => by
    obtain ⟨s', hs', h1⟩ : Ψ (B.run s) ∈ A.run '' Icc u t := himg ▸ mem_image_of_mem _ (mem_image_of_mem _ hs)
    obtain ⟨z, hz, h2⟩ := hin s' hs'
    exact ⟨M z, hbd z hz, gi (by rw [← h1, h2, gl.back z hz])⟩
  obtain ⟨fA, θA, w₁, c₁, h₁, F₁, tA, mA, eA, sA, trA, FA, cA, iA, pA, kA⟩ := RA
  obtain ⟨fB, θB, w₂, c₂, h₂, F₂, tB, mB, eB, sB, trB, FB, cB, iB, pB, kB⟩ := RB
  obtain ⟨φ₁, τ₁, S₁, N₁, P₁, hτ₁, hφ₁, hx₁, L₁⟩ := leg hA hu0 hu.2 hq.1 hq.2 hin tA sA trA FA cA iA pA
  obtain ⟨φ₂, τ₂, S₂, N₂, P₂, hτ₂, hφ₂, hx₂, L₂⟩ := leg hB he.1.le he.2 hp.1 hp.2 hin' tB sB trB FB cB iB pB
  have hx : (x : ℂ) ∈ ball (y : ℂ) ρ := by
    obtain ⟨z, hz, h1⟩ := hin u ⟨le_rfl, hu.2⟩
    rwa [show (x : ℂ) = z from OnePoint.coe_injective (hx₁.symm.trans h1)]
  -- the closed sets agree close to `y`
  have hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ seen S A u ↔ M z ∈ seen S' B e := by
    intro z hz
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hfar z hz
    rw [seen_iff hu0 (hu.2.trans ht.2.le), seen_iff he.1.le (he.2.trans hv.2.le)]
    have h1 := imF gc ha₀.1 hu.1.le (hu.2.trans ht.2.le) hb₀.1 hbe.le (he.2.trans hv.2.le) hpre'
    have h0 : pt z ∈ Ψ '' (B.run '' Icc b₀ e) ↔ pt (M z) ∈ B.run '' Icc b₀ e :=
      ⟨by rintro ⟨w, hw, h2⟩; rwa [show pt (M z) = w from gi ((gl.back z hz).trans h2.symm)], fun h2 => ⟨_, h2, gl.back z hz⟩⟩
    rw [← Icc_union_Icc_eq_Icc ha₀.1 hu.1.le, ← Icc_union_Icc_eq_Icc hb₀.1 hbe.le, image_union, image_union, h1, mem_union, mem_union, h0]
    constructor
    · rintro (h2 | h2 | h2)
      · exact absurd h2 n1
      · exact absurd h2 n2
      · exact Or.inr (Or.inr h2)
    · rintro (h2 | h2 | h2)
      · exact absurd h2 n3
      · exact absurd h2 n4
      · exact Or.inr (Or.inr h2)
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := leg_fill hA hu0 hq.2 tA sA P₁ hτ₁ L₁ (fun z hz => (hfar z hz).1.1)
    fun w hw => (hside w hw).1
  have hr' : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * ((M w).re - r') := fun w hw => (hside w hw).2
  have hO := mov_over hM tA tB hx hT
  have hL := hM.loc (ρ := ρ) tA.plate
  have hP := mov_crs hM tA tB hx hT hr'
  set P := N59_1Fin.trans (M ∘ fA) fB with hPd
  have hUo : IsOpen (zone fA y ρ) := zone_open tA.plate
  have hUb : ∀ z ∈ zone fA y ρ, z ∈ Hbar → fA z ∈ ball (y : ℂ) ρ := fun z hz hz' => zone_up hz hz'
  set U := zone fA y ρ with hU
  have hP0 := hP.zero
  have h0U : (0 : ℂ) ∈ U := k7 k3
  have hPeq := hP.eq
  have hPH := hP.bar
  have hsymU : ∀ z ∈ U, conj z ∈ U := fun z hz => zone_symm hz
  -- the marks
  have mark : ∀ w ∈ σ.ray, (w : ℂ) ∈ U → (fA w).re ∉ bA.changes ∧ (M (fA w)).re ∉ bB.changes := by
    intro w hw hwU
    have h1 := tA.im_ray hw
    have h2 := hUb _ hwU (real_mem w)
    have h3 := tA.free w hw
    rw [real_of h1] at h2 h3 ⊢
    have h6 : ∀ v₀ : ℝ, (fA w).re = v₀ → (v₀ : ℂ) ∈ ball (y : ℂ) ρ → (v₀ : ℂ) ∉ seen S A u → v₀ ∉ bA.changes ∧ (M v₀).re ∉ bB.changes := by
      intro v₀ _ g2 g3
      rcases hcase with ⟨h4, -⟩ | h4
      · have h5 : (x : ℂ) = y := OnePoint.coe_injective (hx₁.symm.trans ((congrArg A.run h4).trans hy))
        have g4 : v₀ ≠ y := fun g5 => g3 (by rw [g5, ← h5]; exact tA.mem)
        exact ⟨fun g5 => g4 (hch _ g2 (Or.inl g5)), fun g5 => g4 (hch _ g2 (Or.inr g5))⟩
      · refine ⟨fun g5 => ?_, fun g5 => ?_⟩
        · have g6 := hch _ g2 (Or.inl g5); rw [g6] at g5; exact h4.1 g5
        · have g6 := hch _ g2 (Or.inr g5); rw [g6] at g5; exact h4.2 g5
    exact h6 _ rfl h2 h3
  have hm₁ : ∀ m ∈ w₁.marks, (m : ℂ) ∈ K → m = 0 := by
    intro m hm hmK
    refine (k8 m hmK).resolve_right fun h1 => ?_
    have h2 : m ≠ 0 := fun h3 => by rw [h3] at h1; exact absurd (show (0 : ℝ) < σ.sign * 0 from h1) (by simp)
    exact (mark m h1 (k7 hmK)).1 (kA m hm h2 (tA.free m h1))
  have hm₂ : ∀ m ∈ w₂.marks, (m : ℂ) ∈ P '' K → m = 0 := by
    rintro m hm ⟨z, hz, h1⟩
    have h2 : z.im = 0 := hP.im z (k7 hz) (by rw [h1, Complex.ofReal_im])
    have h3 := real_of h2
    rw [h3] at hz h1
    rcases k8 _ hz with h4 | h4
    · rw [h4, Complex.ofReal_zero, hP0] at h1
      exact Complex.ofReal_injective (h1.symm.trans Complex.ofReal_zero.symm)
    · exfalso
      have h5 : m ∈ σ.ray := by have := (hP.ray _ h4 (k7 hz)).2; rwa [h1, Complex.ofReal_re] at this
      have h6 : m ≠ 0 := fun h7 => by rw [h7] at h5; exact absurd (show (0 : ℝ) < σ.sign * 0 from h5) (by simp)
      have h7 := kB m hm h6 (tB.free m h5)
      rw [← h1, hPeq _ (k7 hz) (real_mem _)] at h7
      exact (mark _ h4 (k7 hz)).2 h7
  have hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ w : ℝ, (w : ℂ) ∈ V ∧ Tendsto (fun z => η (fA z) + θA z - θB (P z)) (𝓝[H] (w : ℂ)) (𝓝 0) := by
    intro V hV h0V
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hV.inter hUo) 0 ⟨h0V, h0U⟩
    have hs0 : 0 < δ / 2 := by positivity
    obtain ⟨hwV, hwU⟩ := hb (show ((σ.sign * (δ / 2) : ℝ) : ℂ) ∈ ball 0 δ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign],
        one_mul, abs_of_pos hs0]; linarith)
    exact ⟨_, hwV, mov_flat hM tA tB hx hT hr' (ray_of σ hs0) hwU⟩
  -- the comparison
  have hpt : ∀ s ∈ Icc 0 τ₂, ∀ z, c₂.run s = pt z → z ∈ P '' K := by
    intro s hs z hz
    obtain ⟨g1, z', hz', g2, g3, g4⟩ := L₂ s hs
    have g5 : z' = z := OnePoint.coe_injective (g2.symm.trans hz)
    rw [g5] at hz' g3 g4
    obtain ⟨s', hs', g6⟩ : Ψ (B.run (φ₂ s)) ∈ A.run '' Icc u t := himg ▸ mem_image_of_mem _ (mem_image_of_mem _ g1)
    have g7 := P₁.maps (le_refl 0) hτ₁.1 hτ₁.2.le
    rw [P₁.zero, hφ₁] at g7
    obtain ⟨s₁, hs₁, g8⟩ : s' ∈ φ₁ '' Icc 0 τ₁ := g7 ▸ hs'
    obtain ⟨-, z₁, hz₁, n1, n2, n3⟩ := L₁ s₁ hs₁
    have hz₁K : z₁ ∈ K := k6 s₁ hs₁ z₁ n1
    have n5 := hPeq z₁ (k7 hz₁K) hz₁
    have n4 : fB z = M (fA z₁) := OnePoint.coe_injective (gi (by
      show Ψ (pt (fB z)) = Ψ (pt (M (fA z₁)))
      rw [gl.back _ n2, n3, g8, g6, g4]))
    refine ⟨z₁, hz₁K, ?_⟩
    by_cases n6 : fB z ∈ seen S' B e
    · -- the tip
      have m1 : φ₂ s ≤ 1 := g1.2.trans hv.2.le
      have m11 : pt (fB z) ∉ S'.trace := by rw [n4]; exact (hfar _ n2).2.1
      have m2 : φ₂ s = e := not_seen hB he.1.le g1.1 m1 g4 m11 n6
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ₂.2.le⟩
      have m3 : s = 0 := P₂.mono.injOn hs01 ⟨le_rfl, zero_le_one⟩ (m2.trans P₂.zero.symm)
      have m4 : z = 0 := by
        rw [m3] at hz
        exact (OnePoint.coe_injective ((show pt 0 = c₂.run 0 from sB.symm).trans hz)).symm
      have m5 : A.run s' = A.run u := by rw [g6, m2]; exact hut.symm
      have m6 : s' = u := hA ⟨hu0.trans hs'.1, hs'.2.trans ht.2.le⟩ ⟨hu0, hu.2.trans ht.2.le⟩ m5
      have m7 : s₁ = 0 := P₁.mono.injOn ⟨hs₁.1, hs₁.2.trans hτ₁.2.le⟩ ⟨le_rfl, zero_le_one⟩ ((g8.trans m6).trans P₁.zero.symm)
      have m8 : z₁ = 0 := by
        rw [m7] at n1
        exact (OnePoint.coe_injective ((show pt 0 = c₁.run 0 from sA.symm).trans n1)).symm
      rw [m8, m4, hP0]
    · exact (tB.single hz' (hPH _ (k7 hz₁K) hz₁) (n4.trans n5.symm) n6).symm
  obtain ⟨φ, hφ⟩ := part_param hA ha₀.1 (ha₀.2.trans hq.1) hq.2
  obtain ⟨ψ, hψ⟩ := part_param hB' hb₀'.1 (hb₀'.2.trans hp'.1) hp'.2
  have sc := arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2
  have sd := arc_simple hB' hb₀'.1 (hb₀'.2.trans hp'.1) hp'.2
  have hev' : κ e ≤ κ v := hκ.mono.monotoneOn he1 hv1 he.2
  obtain ⟨s₁, hs₁, es₁⟩ := hφ.surj ⟨hu.1.le, hu.2.trans hq.1.le⟩
  obtain ⟨t₁, ht₁, et₁⟩ := hφ.surj ⟨ha₀.2.le, hq.1.le⟩
  obtain ⟨s₂, hs₂, es₂⟩ := hψ.surj ⟨hbe'.le, hev'.trans hp'.1.le⟩
  obtain ⟨t₂, ht₂, et₂⟩ := hψ.surj ⟨hb₀'.2.le, hp'.1.le⟩
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have l₁ : 0 < s₁ := (hφ.mono.lt_iff_lt I0 hs₁).1 (by rw [hφ.zero, es₁]; exact hu.1)
  have l₂ : s₁ ≤ t₁ := (hφ.mono.le_iff_le hs₁ ht₁).1 (by rw [es₁, et₁]; exact hu.2)
  have l₃ : t₁ < 1 := (hφ.mono.lt_iff_lt ht₁ I1).1 (by rw [et₁, hφ.one]; exact hq.1)
  have r₁ : 0 < s₂ := (hψ.mono.lt_iff_lt I0 hs₂).1 (by rw [hψ.zero, es₂]; exact hbe')
  have r₂ : s₂ ≤ t₂ := (hψ.mono.le_iff_le hs₂ ht₂).1 (by rw [es₂, et₂]; exact hev')
  have r₃ : t₂ < 1 := (hψ.mono.lt_iff_lt ht₂ I1).1 (by rw [et₂, hψ.one]; exact hp'.1)
  have hret₁ : (c₁.part 0 τ₁).trace ⊆ pt '' K := by
    rw [N47_3Fin.trace_part c₁ le_rfl hτ₁.1 hτ₁.2.le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, z, -, h1, -⟩ := L₁ s hs
    exact ⟨z, k6 s hs z h1, h1.symm⟩
  have hret₂ : (c₂.part 0 τ₂).trace ⊆ pt '' (P '' K) := by
    rw [N47_3Fin.trace_part c₂ le_rfl hτ₂.1 hτ₂.2.le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, z, -, h1, -⟩ := L₂ s hs
    exact ⟨z, hpt s hs z h1, h1.symm⟩
  have hmp : c₂.map (Ψ ∘ F₂) = (B.map Ψ).part (κ e) (κ p) := by
    rw [hκ.part gc gi hB he.1.le (he.2.trans_lt hp.1) hp.2, ← pB]
    exact (N17_2Chart.map_map isClosed_closure.isCompact isCompact_univ trB cB (mapsTo_univ _ _) gc.continuousOn).symm
  refine hκ.ahead gc gi hB ⟨hv.1.le, hv.2⟩ (glo_end hk gc gi hC hUo hP k1 k2 k3 k4 k5 k7 (loc_lift hL tB.plate hO) hm₁ hm₂ hG hsymU mA mB
    (by rw [eA, eB]; exact mov_field hM tA.plate tB.plate hO hg) sA sB trA trB cA cB iA iB N₁ N₂ (fun z hz => ?_) hA hB' ha₀ hb₀'
    (by rw [hκ.run v hv1]; exact hrun) hq hp' hφ hψ hs₁ ht₁ hs₂ ht₂ es₁ et₁ es₂ et₂ l₁ l₂ l₃ r₁ r₂ r₃ hpre pA hmp hτ₁ hτ₂ ?_ ?_ hret₁ hret₂)
  · show F₁ (pt z) = Ψ (F₂ (pt (P z)))
    rw [FA z hz.2, FB _ (hPH z hz.1 hz.2), hPeq z hz.1 hz.2, gl.back _ (hUb z hz.1 hz.2)]
  · rw [← hφ₁]; exact P₁.run τ₁ ⟨hτ₁.1, hτ₁.2.le⟩
  · show Ψ (F₂ (c₂.run τ₂)) = _
    rw [show F₂ (c₂.run τ₂) = B.run (φ₂ τ₂) from (P₂.run τ₂ ⟨hτ₂.1, hτ₂.2.le⟩).symm, hφ₂, hκ.run v hv1]

end IGBlueprint.Lib.N69_2Fin
