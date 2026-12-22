import IGBlueprint.Lib.N10_9FinMd
import IGBlueprint.Lib.N10_9OrFin
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.S10EndData

/-!
# Node 10.9: patterns of reversed curves

`Fx O`: the pattern `O` seen from the other end. `occ_ce`: patterns of the curve with exchanged ends; `Fx_*`: the patterns of
node 10.9 seen from the other end; `sev_occ`: curves with the same visits near an end have the same patterns there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N3_2 (exchange_exchange)
open IGBlueprint.Lib.N10_8Fin (high_exch low_exch)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The pattern in the opposite order. -/
def Rr (O : Set Tr) : Set Tr := {x | (x.2.2, x.2.1, x.1) ∈ O}

/-- The pattern seen from the other end. -/
def Fx (O : Set Tr) : Set Tr := {x | (exchange x.2.2, exchange x.2.1, exchange x.1) ∈ O}

theorem Rr_Rr (O : Set Tr) : Rr (Rr O) = O := rfl

theorem Fx_Fx (O : Set Tr) : Fx (Fx O) = O := by
  ext x; show (exchange (exchange x.1), exchange (exchange x.2.1), exchange (exchange x.2.2)) ∈ O ↔ _
  simp only [exchange_exchange]

theorem Fx_mono {O O' : Set Tr} (h : O ⊆ O') : Fx O ⊆ Fx O' := fun _ hx => h hx

theorem Fx_union (O O' : Set Tr) : Fx (O ∪ O') = Fx O ∪ Fx O' := rfl

theorem isOpen_Fx {O : Set Tr} (hO : IsOpen O) : IsOpen (Fx O) := by
  have hc : Continuous exchange := N17_2Rev.continuous_exchange
  exact hO.preimage ((hc.comp (continuous_snd.comp continuous_snd)).prodMk
    ((hc.comp (continuous_fst.comp continuous_snd)).prodMk (hc.comp continuous_fst)))

theorem occ_mono {f : I → Sph} {O O' : Set Tr} (h : O ⊆ O') : Occ f O → Occ f O' :=
  fun ⟨s, u, t, h1, h2, h3⟩ => ⟨s, u, t, h1, h2, h h3⟩

theorem occ_union {f : I → Sph} {O O' : Set Tr} : Occ f (O ∪ O') ↔ Occ f O ∨ Occ f O' := by
  constructor
  · rintro ⟨s, u, t, h1, h2, h3 | h3⟩
    exacts [Or.inl ⟨s, u, t, h1, h2, h3⟩, Or.inr ⟨s, u, t, h1, h2, h3⟩]
  · rintro (h | h)
    exacts [occ_mono subset_union_left h, occ_mono subset_union_right h]

theorem occ_rev (c : Curve) (O : Set Tr) : Occ c.rev.rep O ↔ Occ c.rep (Rr O) := by
  rw [N17_2Rev.rev_eq, occ_raw]
  constructor
  · rintro ⟨s, u, t, h1, h2, h3⟩
    exact ⟨unitInterval.symm t, unitInterval.symm u, unitInterval.symm s, unitInterval.symm_le_symm.2 h2,
      unitInterval.symm_le_symm.2 h1, h3⟩
  · rintro ⟨s, u, t, h1, h2, h3⟩
    refine ⟨unitInterval.symm t, unitInterval.symm u, unitInterval.symm s, unitInterval.symm_le_symm.2 h2,
      unitInterval.symm_le_symm.2 h1, ?_⟩
    simp only [N17_2Rev.revRaw_apply, unitInterval.symm_symm]
    exact h3

theorem occ_mapc (c : Curve) {f : SphereMap} (hf : Continuous f) (O : Set Tr) :
    Occ (c.map f).rep O ↔ Occ (f ∘ c.rep) O := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hf.continuousOn, occ_raw]
  rfl

/-- **Patterns of the curve with exchanged ends.** -/
theorem occ_ce (c : Curve) (O : Set Tr) : Occ (changeEnds c).rep O ↔ Occ c.rep (Fx O) := by
  show Occ (c.rev.map exchange).rep O ↔ _
  rw [occ_mapc _ N17_2Rev.continuous_exchange,
    show Occ (exchange ∘ c.rev.rep) O ↔ Occ c.rev.rep {x | (exchange x.1, exchange x.2.1, exchange x.2.2) ∈ O} from
      Iff.rfl, occ_rev]
  exact Iff.rfl

theorem occ_ce' (c : Curve) (O : Set Tr) : Occ c.rep O ↔ Occ (changeEnds c).rep (Fx O) := by
  rw [occ_ce, Fx_Fx]

/-! ### The exchange and the patterns -/

theorem dist_exch (p q : Sph) : dist (exchange p) (exchange q) = dist p q := by
  have h := N6_3.iso_exchange p q
  have key : ∀ x y : Sph, dist x y = 2 * Real.sin (sdist x y / 2) := fun x y => by
    rw [CurveBorel.sph_dist, CurveBorel.sdist_eq, mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (by linarith [CurveBorel.sarg_nonneg x y])]
    have h1 := CurveBorel.sph_dist x y
    have h2 : dist x y ≤ 2 := by
      rw [show dist x y = dist (CurveBorel.vec x) (CurveBorel.vec y) from rfl]
      refine (dist_le_norm_add_norm _ _).trans ?_
      rw [CurveBorel.norm_vec, CurveBorel.norm_vec]; norm_num
    linarith
  rw [key, key, h]

theorem exch_dl (h : ℝ) (p : Sph) : exchange (dl h p) = dl (-h) (exchange p) := by
  have := N17_2Rev.dilation_exchange (Real.exp_pos (- -h)) p
  unfold dl
  rw [← Real.exp_neg, neg_neg] at this
  rw [neg_neg]; exact this.symm

theorem Fx_sh (h : ℝ) (O : Set Tr) : Fx (sh h O) = sh (-h) (Fx O) := by
  ext x
  show (dl h (exchange x.2.2), dl h (exchange x.2.1), dl h (exchange x.1)) ∈ O ↔
    (exchange (dl (-h) x.2.2), exchange (dl (-h) x.2.1), exchange (dl (-h) x.1)) ∈ O
  simp only [exch_dl, neg_neg]

theorem exch_wd {A : ℝ} {p : Sph} : exchange p ∈ Wd A ↔ p ∈ Wd A := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨low_exch.1 h2, by simpa using high_exch.1 h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨high_exch.2 (by simpa using h2), low_exch.2 h1⟩

theorem Fx_Rt (ℓ g : ℝ) : Fx (Rt ℓ g) = Rt (-ℓ) g := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have := low_exch.1 h2; rwa [show -(ℓ - g) = -ℓ + g by ring] at this,
      by have := high_exch.1 h1; rwa [show -(ℓ + g) = -ℓ - g by ring] at this⟩
  · rintro ⟨h1, h2⟩
    exact ⟨high_exch.2 (by rwa [show -(ℓ + g) = -ℓ - g by ring]),
      low_exch.2 (by rwa [show -(ℓ - g) = -ℓ + g by ring])⟩

theorem Fx_LpP (A A' : ℝ) (ρ : ℕ → ℝ) : Fx (LpP A A' ρ) = LpP A A' ρ := by
  have key : ∀ x, x ∈ LpP A A' ρ → x ∈ Fx (LpP A A' ρ) := by
    rintro x ⟨h1, h2, h3, n, h4, h5⟩
    refine ⟨exch_wd.2 h2, exch_wd.2 h1, exch_wd.2 h3, n, ?_, ?_⟩
    · rw [dist_exch, dist_comm]; exact h4
    · rw [dist_exch, dist_exch]; exact h5.symm
  refine Subset.antisymm (fun x hx => ?_) key
  have h := key _ hx
  show x ∈ LpP A A' ρ
  have e : x ∈ Fx (Fx (LpP A A' ρ)) := h
  rwa [Fx_Fx] at e

theorem Fx_OnP (K : Set Sph) : Fx (OnP K) = OnP (exchange ⁻¹' K) := by
  ext x; exact ⟨fun ⟨a, b, c⟩ => ⟨c, b, a⟩, fun ⟨a, b, c⟩ => ⟨c, b, a⟩⟩

theorem exch_near {δ : ℝ} {K : Set Sph} {p : Sph} :
    (∃ y ∈ K, dist (exchange p) y < δ) ↔ ∃ y ∈ exchange '' K, dist p y < δ := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by rwa [← dist_exch, exchange_exchange]⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
    exact ⟨y, hy, by rwa [← dist_exch, exchange_exchange] at h⟩

theorem exch_NrP (A δ : ℝ) (K : Set Sph) : exchange ⁻¹' NrP A δ K = NrP A δ (exchange '' K) := by
  ext p; exact and_congr exch_wd exch_near

theorem exch_infDist (p : Sph) (F : Set Sph) : infDist (exchange p) F = infDist p (exchange '' F) := by
  have hi : Isometry exchange := Isometry.of_dist_eq dist_exch
  rw [← infDist_image hi, exchange_exchange]

theorem exch_ClP (A d δ : ℝ) (K F : Set Sph) :
    exchange ⁻¹' ClP A d δ K F = ClP A d δ (exchange '' K) (exchange '' F) := by
  ext p
  refine and_congr exch_wd (and_congr exch_near ?_)
  rw [exch_infDist]

theorem exch_log (z : ℂ) : exchange (logPoint z) = logPoint (-z + π * Complex.I) := by
  have hz := Complex.exp_ne_zero z
  show exchange (pt _) = pt _
  rw [N6_3.exchange_pt hz, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg, mul_neg_one]

theorem exch_wp (s : Side) (n : ℕ) : exchange (logPoint (wp s n)) = logPoint (wp s.opp (pn n)) := by
  rw [exch_log]
  congr 1
  apply Complex.ext
  · simp [wp, ws_pn]
  · cases s <;> simp [wp, bankCoord, Side.opp, Side.select]

theorem exch_DkP (A : ℝ) (s : Side) {r : ℕ → ℝ} (hr : ∀ n, r (pn n) = r n) :
    exchange ⁻¹' DkP A s r = DkP A s.opp r := by
  ext p
  refine and_congr exch_wd ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact ⟨pn n, by rwa [← exch_wp, hr, ← dist_exch, exchange_exchange]⟩
  · rintro ⟨n, hn⟩
    refine ⟨pn n, ?_⟩
    have h := exch_wp s.opp n
    rw [show s.opp.opp = s by cases s <;> rfl] at h
    rwa [← h, hr, dist_exch]

/-! ### The same visits near an end -/

theorem part_piece (c : Curve) (a b : ℝ) : c.part a b = Curve.ofRaw (N17_2Raw.piece c.rep a b) := by
  rw [N17_2Glue.part_eq]
  congr 1
  ext s
  rw [N17_2Glue.partRaw_apply, N17_2Raw.piece_apply, N17_2Window.run_eq]

theorem occ_part {b : Curve} {t : ℝ} (ht : t ∈ I) {O : Set Tr} (h : Occ (b.part 0 t).rep O) : Occ b.rep O := by
  have e : b.part 0 t = Curve.ofRaw (N17_2Raw.piece b.rep 0 t) := part_piece b 0 t
  rw [e, occ_raw] at h
  obtain ⟨s, u, v, h1, h2, h3⟩ := h
  have key : ∀ x y : I, x ≤ y → projIcc (0:ℝ) 1 zero_le_one (0 + (t - 0) * x) ≤ projIcc (0:ℝ) 1 zero_le_one (0 + (t - 0) * y) :=
    fun x y hxy => monotone_projIcc _ (by nlinarith [ht.1, show (x:ℝ) ≤ y from hxy])
  exact ⟨_, _, _, key _ _ h1, key _ _ h2, h3⟩

theorem occ_cut {b : Curve} {t : ℝ} (ht : t ∈ I) {O : Set Tr} {R : Set Sph} (hO : ∀ x ∈ O, x.1 ∈ R ∧ x.2.1 ∈ R ∧ x.2.2 ∈ R)
    (hR : Disjoint (b.part t 1).trace R) (h : Occ b.rep O) : Occ (b.part 0 t).rep O := by
  obtain ⟨s, u, v, h1, h2, h3⟩ := h
  have h4 : ∀ x : I, b.rep x ∈ R → (x : ℝ) ≤ t := fun x hx => by
    by_contra hn
    refine disjoint_left.1 hR ?_ hx
    rw [N15_1.trace_part _ ht.1 ht.2 le_rfl]
    exact ⟨x, ⟨(not_le.1 hn).le, x.2.2⟩, N17_2Chart.run_coe b x⟩
  have a3 := h4 v (hO _ h3).2.2
  rcases ht.1.lt_or_eq with h5 | h5
  · have e : b.part 0 t = Curve.ofRaw (N17_2Raw.piece b.rep 0 t) := part_piece b 0 t
    rw [e, occ_raw]
    have hx : ∀ x : I, x ≤ v → (x : ℝ) / t ∈ I := fun x hx =>
      ⟨div_nonneg x.2.1 h5.le, (div_le_one h5).2 ((show (x : ℝ) ≤ v from hx).trans a3)⟩
    have hy : ∀ (x : I) (hx' : x ≤ v), N17_2Raw.piece b.rep 0 t ⟨_, hx x hx'⟩ = b.rep x := fun x hx' => by
      rw [N17_2Raw.piece_apply]
      congr 1
      have e2 : 0 + (t - 0) * ((x : ℝ) / t) = x := by field_simp; ring
      show projIcc (0:ℝ) 1 _ (0 + (t - 0) * ((x : ℝ) / t)) = x
      rw [e2, projIcc_val]
    refine ⟨⟨_, hx s (h1.trans h2)⟩, ⟨_, hx u h2⟩, ⟨_, hx v le_rfl⟩, ?_, ?_, ?_⟩
    · exact Subtype.mk_le_mk.2 (div_le_div_of_nonneg_right (show (s : ℝ) ≤ u from h1) h5.le)
    · exact Subtype.mk_le_mk.2 (div_le_div_of_nonneg_right (show (u : ℝ) ≤ v from h2) h5.le)
    · rw [hy _ (h1.trans h2), hy _ h2, hy _ le_rfl]; exact h3
  · have hv : v = 0 := Subtype.ext (le_antisymm (a3.trans_eq h5.symm) v.2.1)
    subst hv
    have hu : u = 0 := le_antisymm h2 u.2.1
    subst hu
    have hs : s = 0 := le_antisymm h1 s.2.1
    subst hs
    refine ⟨0, 0, 0, le_rfl, le_rfl, ?_⟩
    have e : (b.part 0 t).rep 0 = b.rep 0 := by
      rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
      exact N31_6.start_part b 0 t
    rw [e]; exact h3

/-- **Curves with the same visits near an end have the same patterns there.** -/
theorem sev_occ {R : Region} {c d : Curve} (h : SameEndVisits R c d) {O : Set Tr}
    (hO : ∀ x ∈ O, x.1 ∈ R ∧ x.2.1 ∈ R ∧ x.2.2 ∈ R) (ho : Occ c.rep O) : Occ d.rep O := by
  obtain ⟨a, ⟨t, ht, hta⟩, ⟨t', ht', hta'⟩, h1, -⟩ := h
  have h2 : ∃ x, ∃ t ∈ unitInterval, c.part 0 t = a ∧ c.part t 1 = x := ⟨_, t, ht, hta, rfl⟩
  obtain ⟨v, hv, h3, h4⟩ := Classical.epsilon_spec h2
  have h5 : Disjoint (c.part v 1).trace R := by rw [h4]; exact h1
  have h6 := occ_cut hv hO h5 ho
  rw [h3, ← hta'] at h6
  exact occ_part ht' h6

end IGBlueprint.Lib.N10_9Fin
