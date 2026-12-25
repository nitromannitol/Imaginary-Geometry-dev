import IGBlueprint.Lib.PrintedP5LineStand
import IGBlueprint.Lib.AeFactor

/-!
# IG IV, Theorem 1.7: the integer of a line at a reference size

* `exists_number`: for each size `q` one measurable integer of the field with the jumps of the line up to `q`, on the
  event that `q` is reached;
* `number_change`: the integers at two sizes differ by a measurable function of the line up to the larger size.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin (Arcy arcy_of_cont size_lt rayOf pathOf pathOf_ray)

/-- A function which is constant on the fibres of `pr`, almost surely on an event, is there a measurable function of `pr`. -/
theorem exists_fibre_factor {Ω C Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C]
    [StandardBorelSpace C] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {P : Measure Ω} {pr : Ω → C}
    (hpr : AEMeasurable pr P) {f : Ω → Z} (hf : Measurable f) {E : Set Ω} (hE : MeasurableSet E) {G : Set Ω}
    (hG : ∀ᵐ x ∂P, x ∈ G) (h : ∀ x ∈ G, ∀ y ∈ G, x ∈ E → y ∈ E → pr x = pr y → f x = f y) :
    ∃ g : C → Z, Measurable g ∧ ∀ᵐ x ∂P, x ∈ E → f x = g (pr x) := by
  let S : Set Ω := {x | x ∈ G ∧ pr x = hpr.mk pr x}
  have hS : ∀ᵐ x ∂P, x ∈ S := hG.and hpr.ae_eq_mk
  let B : Set Ω := (toMeasurable P Sᶜ)ᶜ
  have hB : MeasurableSet B := (measurableSet_toMeasurable P Sᶜ).compl
  have hBS : B ⊆ S := compl_subset_comm.1 (subset_toMeasurable P Sᶜ)
  have hBf : ∀ᵐ x ∂P, x ∈ B := by
    have h0 : P (toMeasurable P Sᶜ) = 0 := (measure_toMeasurable _).trans (ae_iff.1 hS)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx using hx
  let ψ : C → Z := fun c => if H : ∃ x, x ∈ E ∩ B ∧ hpr.mk pr x = c then f H.choose else Classical.arbitrary Z
  obtain ⟨g, hg, hgE⟩ := AeFactor.exists_factor hpr.measurable_mk hf (hE.inter hB) (ψ := ψ) fun x hx => by
    have H : ∃ y, y ∈ E ∩ B ∧ hpr.mk pr y = hpr.mk pr x := ⟨x, hx, rfl⟩
    show f x = if H : ∃ y, y ∈ E ∩ B ∧ hpr.mk pr y = hpr.mk pr x then f H.choose else Classical.arbitrary Z
    rw [dif_pos H]
    have h1 := H.choose_spec
    have h2 := hBS hx.2
    have h3 := hBS h1.1.2
    exact h x h2.1 _ h3.1 hx.1 h1.1.1 (h2.2.trans (h1.2.symm.trans h3.2.symm))
  refine ⟨g, hg, ?_⟩
  filter_upwards [hBf] with x hx hxE
  rw [hgE x ⟨hxE, hx⟩, (hBS hx).2]

section Reach

variable {U : Window} {a : Fld U → OffRay} {q : ℝ}

/-- The line reaches the size `q`. -/
def Hits (a : Fld U → OffRay) (q : ℝ) (h : Fld U) : Prop := ∃ t : ℝ, 0 ≤ t ∧ (a h).size t = q

/-- The event that the size `q` is reached, with whole times. -/
def hitSet (a : Fld U → OffRay) (q : ℝ) : Set (Fld U) := {h | ∃ n : ℕ, q ≤ (rayOf (pathOf (a h))).size n}

theorem measurableSet_hitSet (ha : Measurable a) (q : ℝ) : MeasurableSet (hitSet a q) := by
  have e : hitSet a q = ⋃ n : ℕ, {h | q ≤ (rayOf (pathOf (a h))).size n} := by
    ext h
    simp only [hitSet, mem_setOf_eq, mem_iUnion]
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_le measurable_const (measurable_size_pathOf ha (n : ℝ))

theorem mem_hitSet {h : Fld U} (ha : Arcy (a h)) (hq : 0 ≤ q) : h ∈ hitSet a q ↔ Hits a q h := by
  have hray : rayOf (pathOf (a h)) = a h := pathOf_ray ha.1
  show (∃ n : ℕ, q ≤ (rayOf (pathOf (a h))).size n) ↔ _
  rw [hray]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (Nat.cast_nonneg n) (size_cont ha.1 _)
      (show q ∈ Icc ((a h).size 0) ((a h).size n) from ⟨(size_start ha.1).trans_le hq, hn⟩)
    exact ⟨t, ht.1, he⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, size_mono ha ht hn⟩

/-- The size `q` if it is reached, else the size `T`. -/
def hitOr (a : Fld U → OffRay) (q : ℝ) (T : Fld U → ℝ) (h : Fld U) : ℝ := if Hits a q h then q else T h

/-- The indicator of the event that `q` is reached. -/
def hitOne (a : Fld U → OffRay) (q : ℝ) (h : Fld U) : ℝ := if Hits a q h then 1 else 0

theorem aemeasurable_hitOr {P : Measure (Fld U)} (ha : Measurable a) (hn : ∀ᵐ h ∂P, Arcy (a h)) (hq : 0 ≤ q)
    {T : Fld U → ℝ} (hT : AEMeasurable T P) : AEMeasurable (hitOr a q T) P := by
  refine ⟨fun h => if h ∈ hitSet a q then q else hT.mk T h,
    Measurable.ite (measurableSet_hitSet ha q) measurable_const hT.measurable_mk, ?_⟩
  filter_upwards [hn, hT.ae_eq_mk] with h h1 h2
  show (if Hits a q h then q else T h) = if h ∈ hitSet a q then q else hT.mk T h
  rw [← h2]
  exact if_congr (mem_hitSet h1 hq).symm rfl rfl

theorem aemeasurable_hitOne {P : Measure (Fld U)} (ha : Measurable a) (hn : ∀ᵐ h ∂P, Arcy (a h)) (hq : 0 ≤ q) :
    AEMeasurable (hitOne a q) P := by
  refine ⟨fun h => if h ∈ hitSet a q then 1 else 0,
    Measurable.ite (measurableSet_hitSet ha q) measurable_const measurable_const, ?_⟩
  filter_upwards [hn] with h h1
  exact if_congr (mem_hitSet h1 hq).symm rfl rfl

/-- The line stopped at `q`, or at `T` if `q` is not reached. -/
theorem aemeasurable_hitStop {P : Measure (Fld U)} (ha : Measurable a) (hn : ∀ᵐ h ∂P, Arcy (a h)) (hq : 0 ≤ q)
    {T : Fld U → ℝ} (hT : AEMeasurable T P) (hr : ∀ᵐ h ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a h).size t = T h) :
    AEMeasurable (fun h => offStopped (a h) (hitOr a q T h)) P := by
  refine aemeasurable_stopped ha (aemeasurable_hitOr ha hn hq hT) ?_
  filter_upwards [hn, hr] with h h1 h2
  refine ⟨h1, ?_⟩
  by_cases h3 : Hits a q h
  · rw [hitOr, if_pos h3]
    exact h3
  · rw [hitOr, if_neg h3]
    exact h2

end Reach

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {b : Background} {u : ℂ} {v : ℝ}

/-- The integer `N` of the field has the jumps of the line `a` up to the size `q`, for almost all samples. -/
def IsNumber (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (b : Background) (a : Fld b.U → OffRay) (K : Lbl → Fld b.U → Set ℂ) (V : Lbl → Fld b.U → ℂ → ℝ) (q : ℝ)
    (N : Fld b.U → ℤ) (Ω : Set (Fld b.U)) : Prop :=
  (∀ᵐ h ∂b.law, h ∈ Ω) ∧
  (∀ h ∈ Ω, Sample hk hG F φ w h (fun α => K α h) (fun α => V α h) ∧ ClearLine hk hG F φ w h (a h)) ∧
  ∀ h ∈ Ω, ∀ h' ∈ Ω, Hits a q h → offStopped (a h) q = offStopped (a h') q →
    Jumps hk hG F φ w h h' (a h) (a h') (fun α => K α h) (fun α => V α h) (fun α => V α h') q (N h - N h')

variable {a : Fld b.U → OffRay} {T : Fld b.U → ℝ} {M : Fld b.U → Fld b.U}

/-- **The integer at one size.** -/
theorem exists_number (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (hv : φ * (sd p.q).σ = v) (h0 : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U)
    (hS : CommonArc p.q) (ha : OffGraph b p u v a) (hT : LineStop b a T) (hM : LineMean b a T M)
    {C : Lbl → Fld b.U → Curve} {Mr : Lbl → Fld b.U → Fld b.U}
    (hr : ∀ α : Lbl, α.good (Complex.exp u) b.U → RayRecord b p hk hG F φ (Complex.exp u) α (C α) (Mr α))
    (hs : ∀ᵐ h ∂b.law, Sample hk hG F φ (Complex.exp u) h (fun α => (C α h).finiteTrace) fun α => hvalue (Mr α h))
    {q : ℝ} (hq : 0 < q) :
    ∃ N : Fld b.U → ℤ, Measurable N ∧ ∃ Ω : Set (Fld b.U),
      IsNumber hk hG F φ (Complex.exp u) b a (fun α h => (C α h).finiteTrace) (fun α h => hvalue (Mr α h)) q N Ω := by
  have hn : ∀ᵐ h ∂b.law, Arcy (a h) := ha.2.mono fun h h1 => arcy_of_cont h1.1
  have hR := (aemeasurable_hitStop ha.1 hn hq.le hT.1.1 (hT.2.mono fun _ h => h.2)).prodMk
    (aemeasurable_hitOne ha.1 hn hq.le)
  have hone : ∀ h, hitOne a q h = 1 → Hits a q h := fun h h1 => by
    by_contra h2
    rw [hitOne, if_neg h2] at h1
    exact zero_ne_one h1
  have hor : ∀ h, Hits a q h → hitOr a q T h = q := fun h h1 => if_pos h1
  obtain ⟨N, hN, Ω, hΩ, hSt, hJ⟩ := exists_height_integer hb hp hk hG hF hv h0 hu hS ha hT hM hr hs
    (aemeasurable_hitOr ha.1 hn hq.le hT.1.1) hR (E := {y : Curve × ℝ | y.2 = 1})
    (fun h h' he hE => by
      have h1 := hone h hE
      have h2 := hone h' ((congrArg Prod.snd he).symm.trans hE)
      have h3 : offStopped (a h) (hitOr a q T h) = offStopped (a h') (hitOr a q T h') := congrArg Prod.fst he
      have e : hitOr a q T h = hitOr a q T h' := (hor h h1).trans (hor h' h2).symm
      exact ⟨e, by rw [← e] at h3; exact h3⟩)
    (fun h hE => by
      have h1 := hone h hE
      rw [hor h h1]
      exact ⟨hq, h1⟩)
  refine ⟨N, hN, Ω, hΩ, fun h hh => ⟨(hSt h hh).sample, (hSt h hh).clear⟩, fun h hh h' hh' h1 he => ?_⟩
  have h2 : Hits a q h' := reached_of_eq (hSt h hh).clear.arcy.1 hq h1 he
  have H := hJ h hh h' hh' (Prod.ext
    (by
      show offStopped (a h) (hitOr a q T h) = offStopped (a h') (hitOr a q T h')
      rw [hor h h1, hor h' h2, he])
    (by
      show hitOne a q h = hitOne a q h'
      rw [hitOne, hitOne, if_pos h1, if_pos h2])) (if_pos h1)
  rwa [hor h h1] at H

variable {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {w : ℂ} {K : Lbl → Fld b.U → Set ℂ} {V : Lbl → Fld b.U → ℂ → ℝ}
  {q q' S : ℝ} {N N' : Fld b.U → ℤ} {Ω Ω' : Set (Fld b.U)}

/-- The integer at the size `q` has the jumps up to a larger size, if the two lines agree up to there. -/
theorem IsNumber.up (H : IsNumber hk hG F φ w b a K V q N Ω) (hS : CommonArc p.q) (hq : 0 < q) (hqS : q ≤ S) {h h' : Fld b.U}
    (hh : h ∈ Ω) (hh' : h' ∈ Ω) (hs : Hits a S h) (he : offStopped (a h) S = offStopped (a h') S) :
    Jumps hk hG F φ w h h' (a h) (a h') (fun α => K α h) (fun α => V α h) (fun α => V α h') S (N h - N h') := by
  obtain ⟨s, c⟩ := H.2.1 h hh
  obtain ⟨s', c'⟩ := H.2.1 h' hh'
  have hS0 := hq.trans_le hqS
  obtain ⟨D, hD⟩ : ∃ D, Jumps hk hG F φ w h h' (a h) (a h') (fun α => K α h) (fun α => V α h) (fun α => V α h') S D :=
    line_jump hS s s' c c' hS0 hs he
  have hm := time_mem c.arcy hs ⟨hq.le, hqS⟩
  have hsq : Hits a q h := ⟨_, hm.1.1, hm.2⟩
  have heq := stopped_mono c.arcy c'.arcy hs hS0 he hq.le hqS
  rw [← (hD.mono c.arcy hs hq.le hqS).unique (H.2.2 h hh h' hh' hsq heq) s c c' hq hsq heq]
  exact hD

/-- **The change of the size.** The integers at two sizes differ by a function of the line up to the larger one. -/
theorem number_change (H : IsNumber hk hG F φ w b a K V q N Ω) (H' : IsNumber hk hG F φ w b a K V q' N' Ω')
    (hS : CommonArc p.q) (hN : Measurable N) (hN' : Measurable N') (ha : Measurable a) (hT : LineStop b a T)
    (hq : 0 < q) (hqq : q ≤ q') :
    ∃ D : Curve → ℤ, Measurable D ∧ ∀ᵐ h ∂b.law, Hits a q' h → N h = N' h + D (offStopped (a h) q') := by
  have : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn b.U
  have hq' := hq.trans_le hqq
  have hn : ∀ᵐ h ∂b.law, Arcy (a h) := H.1.mono fun h h1 => (H.2.1 h h1).2.arcy
  have hor : ∀ h, Hits a q' h → hitOr a q' T h = q' := fun h h1 => if_pos h1
  obtain ⟨D, hD, h1⟩ := exists_fibre_factor (P := b.law)
    (aemeasurable_hitStop ha hn hq'.le hT.1.1 (hT.2.mono fun _ h => h.2)) (hN.sub hN') (measurableSet_hitSet ha q')
    (H.1.and H'.1) fun x hx y hy hxE hyE he => by
      have cx := H.2.1 x hx.1
      have cy := H.2.1 y hy.1
      have rx := (mem_hitSet cx.2.arcy hq'.le).1 hxE
      have ry := (mem_hitSet cy.2.arcy hq'.le).1 hyE
      rw [hor x rx, hor y ry] at he
      have e := (H.up hS hq hqq hx.1 hy.1 rx he).unique (H'.2.2 x hx.2 y hy.2 rx he) cx.1 cx.2 cy.2 hq' rx he
      show N x - N' x = N y - N' y
      omega
  refine ⟨D, hD, ?_⟩
  filter_upwards [h1, hn] with h h2 h3 h4
  have h5 : N h - N' h = D (offStopped (a h) (hitOr a q' T h)) := h2 ((mem_hitSet h3 hq'.le).2 h4)
  rw [hor h h4] at h5
  omega

end IGBlueprint.PrintedP5
