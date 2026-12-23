import IGBlueprint.Lib.N11_4RdjTimes
import IGBlueprint.Lib.S2_N11_4ProtectedArrCurve

/-!
# Node 11.4, `JoinPart` of the walks: segments of paths

A part of a walk is a segment `seg F a b` of its path. `seg_move`: a time of one of two equal segments has its time on the other one.
`prefix_seg`, `sev_iff`: initial parts and common visits near an end, in terms of times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

variable {F G : ℝ → Sph} {a b c a' b' c' : ℝ}

theorem mem_I (ha : a ∈ I) (hb : b ∈ I) {u : ℝ} (hu : u ∈ Icc a b) : u ∈ I := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩

/-- **A time of one of two equal segments has its time on the other one.** -/
theorem seg_move (hF : ContinuousOn F I) (hG : ContinuousOn G I) (ha : a ∈ I) (hb : b ∈ I) (ha' : a' ∈ I) (hb' : b' ∈ I)
    (hab' : a' ≤ b') (h : seg F a b = seg G a' b') {u : ℝ} (hu : u ∈ Icc a b) :
    ∃ u' ∈ Icc a' b', F u = G u' ∧ seg F a u = seg G a' u' ∧ seg F u b = seg G u' b' := by
  obtain ⟨x, hx, e, -⟩ := lin_mem' hu
  obtain ⟨φ, f1, f2, f3, f4, f5, -, f7⟩ := N11_1FinFin.clock_exists (seg_cont hF ha hb)
  obtain ⟨ψ, g1, g2, g3, g4, g5, g6, g7⟩ := N11_1FinFin.clock_exists (seg_cont hG ha' hb')
  obtain ⟨y, hy, ey⟩ := g6 (φ x) (f3 hx)
  have e0 : a + (b - a) * 0 = a := by ring
  have e1 : a + (b - a) * 1 = b := by ring
  have e0' : a' + (b' - a') * 0 = a' := by ring
  have e1' : a' + (b' - a') * 1 = b' := by ring
  have h' : Curve.ofFun (fun x => F (a + (b - a) * x)) = Curve.ofFun fun x => G (a' + (b' - a') * x) := h
  refine ⟨a' + (b' - a') * y, ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩, ?_, ?_, ?_⟩
  · rw [e]
    have h1 := f7 x hx
    have h2 := g7 y hy
    rw [ey, ← h', h1] at h2
    exact h2
  · have h1 := part_seg f1 f2 f3 f7 I0 hx
    have h2 := part_seg g1 g2 g3 g7 I0 hy
    rw [f4] at h1
    rw [g4, ey, ← h', h1] at h2
    have h3 := seg_seg F a b 0 x
    have h4 := seg_seg G a' b' 0 y
    rw [e0, ← e] at h3
    rw [e0'] at h4
    rw [← h3, ← h4]; exact h2
  · have h1 := part_seg f1 f2 f3 f7 hx I1
    have h2 := part_seg g1 g2 g3 g7 hy I1
    rw [f5] at h1
    rw [g5, ey, ← h', h1] at h2
    have h3 := seg_seg F a b x 1
    have h4 := seg_seg G a' b' y 1
    rw [e1, ← e] at h3
    rw [e1'] at h4
    rw [← h3, ← h4]; exact h2

theorem seg_glue (hF : ContinuousOn F I) (hG : ContinuousOn G I) (ha : a ∈ I) (hc : c ∈ I) (hb : b ∈ Icc a c)
    (ha' : a' ∈ I) (hc' : c' ∈ I) (hb' : b' ∈ Icc a' c') (h1 : seg F a b = seg G a' b') (h2 : seg F b c = seg G b' c') :
    seg F a c = seg G a' c' := by
  rw [← seg_join' hF ha hc hb, ← seg_join' hG ha' hc' hb', h1, h2]

theorem seg_finish (hF : ContinuousOn F I) (hG : ContinuousOn G I) (ha : a ∈ I) (hb : b ∈ I) (ha' : a' ∈ I) (hb' : b' ∈ I)
    (h : seg F a b = seg G a' b') : F a = G a' ∧ F b = G b' := by
  have h1 := seg_ends hF ha hb
  have h2 := seg_ends hG ha' hb'
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- The same from the end backwards. -/
theorem seg_flip (F : ℝ → Sph) (a b : ℝ) : seg (fun u => F (1 - u)) a b = seg F (1 - a) (1 - b) := by
  refine N5_2.ofFun_congr fun x _ => ?_
  show F (1 - (a + (b - a) * x)) = F (1 - a + (1 - b - (1 - a)) * x)
  congr 1; ring

theorem flip_cont (hF : ContinuousOn F I) : ContinuousOn (fun u => F (1 - u)) I :=
  hF.comp (by fun_prop) fun _ hu => flip_mem hu

theorem flip_inj (hF : InjOn F I) : InjOn (fun u => F (1 - u)) I := fun u hu v hv e => by
  have := hF (flip_mem hu) (flip_mem hv) e
  linarith

/-! ### Initial parts -/

theorem prefix_seg (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) {d : Curve} :
    d.Prefix (seg F a b) ↔ ∃ u ∈ Icc a b, d = seg F a u := by
  have e0 : a + (b - a) * 0 = a := by ring
  have key : ∀ y, N11_1FinFin.upTo (fun x => F (a + (b - a) * x)) y = seg F a (a + (b - a) * y) := fun y => by
    rw [← seg_upTo]
    have := seg_seg F a b 0 y
    rw [e0] at this
    exact this
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := (N11_1FinFin.prefix_iff (seg_cont hF ha hb)).1 h
    exact ⟨a + (b - a) * y, ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩, e.trans (key y)⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨y, hy, e, -⟩ := lin_mem' hu
    exact (N11_1FinFin.prefix_iff (seg_cont hF ha hb)).2 ⟨y, hy, by rw [key, ← e]⟩

theorem rest_miss (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) {u : ℝ} (hu : u ∈ Icc a b) {Z : Set Sph} :
    Disjoint ((seg F a b).after (seg F a u)).trace Z ↔ ∀ v ∈ Icc u b, F v ∉ Z := by
  rw [rest_up hF ha hb hu, disjoint_left]
  constructor
  · intro h v hv hz
    exact h ((seg_mem hF (mem_I ha hb hu) hb hu.2).2 ⟨v, hv, rfl⟩) hz
  · intro h q hq hz
    obtain ⟨v, hv, rfl⟩ := (seg_mem hF (mem_I ha hb hu) hb hu.2).1 hq
    exact h v hv hz

/-- An initial part after which the path is away from `Z`. -/
theorem prefix_iff (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) {P : Curve → Prop} {Z : Set Sph} :
    (∃ d, d.Prefix (seg F a b) ∧ P d ∧ Disjoint ((seg F a b).after d).trace Z) ↔
      ∃ u ∈ Icc a b, P (seg F a u) ∧ ∀ v ∈ Icc u b, F v ∉ Z := by
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    obtain ⟨u, hu, rfl⟩ := (prefix_seg hF ha hb hab).1 h1
    exact ⟨u, hu, h2, (rest_miss hF ha hb hu).1 h3⟩
  · rintro ⟨u, hu, h2, h3⟩
    exact ⟨_, (prefix_seg hF ha hb hab).2 ⟨u, hu, rfl⟩, h2, (rest_miss hF ha hb hu).2 h3⟩

/-- The same visits near an end, in terms of times. -/
def Sev (Z : Set Sph) (F G : ℝ → Sph) (u v : ℝ) : Prop :=
  u ∈ I ∧ v ∈ I ∧ seg F 0 u = seg G 0 v ∧ (∀ t ∈ Icc u 1, F t ∉ Z) ∧ ∀ t ∈ Icc v 1, G t ∉ Z

theorem sev_iff (hF : ContinuousOn F I) (hG : ContinuousOn G I) {Z : Region} :
    SameEndVisits Z (seg F 0 1) (seg G 0 1) ↔ ∃ u v, Sev Z F G u v := by
  constructor
  · rintro ⟨d, h1, h2, h3, h4⟩
    obtain ⟨u, hu, rfl⟩ := (prefix_seg hF I0 I1 zero_le_one).1 h1
    obtain ⟨v, hv, e⟩ := (prefix_seg hG I0 I1 zero_le_one).1 h2
    exact ⟨u, v, hu, hv, e, (rest_miss hF I0 I1 hu).1 h3, (rest_miss hG I0 I1 hv).1 (e ▸ h4)⟩
  · rintro ⟨u, v, hu, hv, e, h3, h4⟩
    exact ⟨seg F 0 u, (prefix_seg hF I0 I1 zero_le_one).2 ⟨u, hu, rfl⟩, (prefix_seg hG I0 I1 zero_le_one).2 ⟨v, hv, e⟩,
      (rest_miss hF I0 I1 hu).2 h3, by rw [e]; exact (rest_miss hG I0 I1 hv).2 h4⟩

theorem Sev.symm {Z : Set Sph} {u v : ℝ} (h : Sev Z F G u v) : Sev Z G F v u := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

/-- The common part may be cut off at an earlier time after which the first path is away from `Z`. -/
theorem Sev.cut {Z : Set Sph} (hF : ContinuousOn F I) (hG : ContinuousOn G I) {u v w : ℝ} (h : Sev Z F G u v) (hw : w ∈ Icc 0 u)
    (hf : ∀ t ∈ Icc w u, F t ∉ Z) : ∃ w' ∈ Icc 0 v, Sev Z F G w w' := by
  obtain ⟨hu, hv, e, h1, h2⟩ := h
  have wI : w ∈ I := mem_I I0 hu hw
  obtain ⟨w', hw', -, e1, e2⟩ := seg_move hF hG I0 hu I0 hv hv.1 e hw
  have wI' : w' ∈ I := mem_I I0 hv hw'
  refine ⟨w', hw', wI, wI', e1, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_total t u with h | h
    · exact hf t ⟨ht.1, h⟩
    · exact h1 t ⟨h, ht.2⟩
  · rcases le_total t v with h | h
    · obtain ⟨t', ht', e3, -⟩ := seg_move hG hF wI' hv wI hu hw.2 e2.symm ⟨ht.1, h⟩
      rw [e3]; exact hf t' ht'
    · exact h2 t ⟨h, ht.2⟩

/-- A time before which the first path has been in `Z` lies in the common part. -/
theorem Sev.le {Z : Set Sph} {u v t : ℝ} (h : Sev Z F G u v) (ht : t ∈ I) (hz : F t ∈ Z) : t < u :=
  not_le.1 fun h1 => h.2.2.2.1 t ⟨h1, ht.2⟩ hz

end IGBlueprint.Lib.N11_4Sdj

end
