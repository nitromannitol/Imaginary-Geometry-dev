import IGBlueprint.Lib.N47_4FinRev
import IGBlueprint.Lib.N47_2FinEdgTop
import IGBlueprint.Lib.N10_3FinC2
import IGBlueprint.Lib.N4_5ZQ

/-!
# Node 47.4: the event that a set lies in the cells is measurable

`Sub u M`: a Borel set of pairs of curves. For the pair of a round band, `z ∈ Sub u M` says that the compact set `M` lies in the cells.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5ZQ (Kc cb isCompact_Kc exists_Kc)

variable {K : ℝ} {u : ℂ} {Z : BankPair} {X : Curve} {t : Sph}

/-- The outer point in the outward coordinates. -/
def PI (u : ℂ) : ℂ := ((-1 : ℝ) : ℂ) * (Star.star u)⁻¹

theorem star_ne {u : ℂ} (hu : u ∈ H) : Star.star u ≠ 0 := fun h => by
  have h1 : (0 : ℝ) < u.im := hu
  have h2 := congrArg Complex.im h
  simp at h2; linarith

theorem out_pole {u : ℂ} (hu : u ∈ H) : toOut u pole = pt (PI u) := N17_2Raw.exchange_pt (star_ne hu)

theorem PI_low {u : ℂ} (hu : u ∈ H) : PI u ∉ H := fun h => by
  have h1 : (0 : ℝ) < u.im := hu
  have h2 : (0 : ℝ) < (PI u).im := h
  have h3 : 0 < Complex.normSq u := Complex.normSq_pos.2 fun h => by rw [h] at h1; simp at h1
  unfold PI at h2
  rw [Complex.im_ofReal_mul, Complex.inv_im] at h2
  have h4 : (Star.star u).im = -u.im := rfl
  have h5 : Complex.normSq (Star.star u) = Complex.normSq u := Complex.normSq_conj u
  rw [h4, h5, neg_neg] at h2
  have : 0 < u.im / Complex.normSq u := div_pos h1 h3
  linarith

/-- **The outward chart is onto.** -/
theorem out_surj {u : ℂ} (hu : u ∈ H) : Function.Surjective (toOut u) := by
  have h1 : (0 : ℝ) < u.im := hu
  have hne : u - Star.star u ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have key : Function.Surjective (diskToHalf u) := by
    intro y
    rcases y with _ | y
    · exact ⟨pt 1, by simp [diskToHalf, pt]; rfl⟩
    · by_cases hy : y = Star.star u
      · exact ⟨pole, by rw [hy]; rfl⟩
      · have h2 : y - Star.star u ≠ 0 := sub_ne_zero.2 hy
        have h3 : (y - u) / (y - Star.star u) ≠ 1 := fun h => by
          rw [div_eq_one_iff_eq h2] at h
          exact hne (by linear_combination -h)
        refine ⟨pt ((y - u) / (y - Star.star u)), ?_⟩
        have h4 : diskToHalf u (pt ((y - u) / (y - Star.star u))) = pt ((u - (y - u) / (y - Star.star u) * Star.star u) / (1 - (y - u) / (y - Star.star u))) := by
          show (if (y - u) / (y - Star.star u) = 1 then pole else pt _) = _
          rw [ite_eq_right h3]
        rw [h4]
        have h5 : (1 : ℂ) - (y - u) / (y - Star.star u) ≠ 0 := fun h => h3 (by linear_combination -h)
        show pt _ = pt y
        congr 1
        rw [div_eq_iff h5]
        field_simp
        ring
  intro y
  obtain ⟨x, hx⟩ := key (exchange y)
  exact ⟨x, by show exchange (diskToHalf u x) = y; rw [hx, N3_2.exchange_exchange]⟩

/-! ### The sets of pairs -/

/-- The pairs with rim off a closed set. -/
def Mis (S : Set Sph) : Set BankPair := {z | ∀ s, Disjoint (z s).trace S}

theorem meas_mis {S : Set Sph} (hS : IsClosed S) : MeasurableSet (Mis S) := by
  have : Mis S = ⋂ s : Side, (fun z : BankPair => z s) ⁻¹' {c : Curve | Disjoint c.trace S} := by ext z; simp [Mis]
  rw [this]
  exact MeasurableSet.iInter fun s => (measurable_pi_apply s) (N6_3Fin.measurableSet_miss hS)

/-- The set of the disc of a plane set. -/
def bk (u : ℂ) (M : Set ℂ) : Set Sph := toOut u ⁻¹' (pt '' M)

theorem closed_bk {u : ℂ} (hu : u ∈ H) {M : Set ℂ} (hM : IsCompact M) : IsClosed (bk u M) :=
  (hM.image OnePoint.continuous_coe).isClosed.preimage (N64_6Fin.out_cont hu)

/-- The pairs for which `ζ` is joined with the outer point. -/
def Ou (u ζ : ℂ) : Set BankPair := ⋃ s : {s : Finset (ℚ × ℚ × ℚ) // ζ ∈ Kc s ∧ PI u ∈ Kc s ∧ IsPreconnected (Kc s)}, Mis (bk u (Kc s.1))

theorem meas_Ou {u : ℂ} (hu : u ∈ H) (ζ : ℂ) : MeasurableSet (Ou u ζ) :=
  MeasurableSet.iUnion fun s => meas_mis (closed_bk hu (isCompact_Kc s.1))

/-- The centre of a rational ball. -/
def ce (q : ℚ × ℚ × ℚ) : ℂ := ((q.1 : ℝ) : ℂ) + ((q.2.1 : ℝ) : ℂ) * Complex.I

/-- The pairs with a ball in the cells. -/
def Bal (u : ℂ) (q : ℚ × ℚ × ℚ) : Set BankPair := {z | (cb q).Nonempty → z ∈ Mis (bk u (cb q)) ∧ z ∉ Ou u (ce q)}

theorem meas_Bal {u : ℂ} (hu : u ∈ H) (q : ℚ × ℚ × ℚ) : MeasurableSet (Bal u q) := by
  by_cases h : (cb q).Nonempty
  · have : Bal u q = Mis (bk u (cb q)) ∩ (Ou u (ce q))ᶜ := by ext z; exact ⟨fun hz => hz h, fun hz _ => hz⟩
    rw [this]; exact (meas_mis (closed_bk hu (isCompact_closedBall _ _))).inter (meas_Ou hu _).compl
  · have : Bal u q = univ := eq_univ_of_forall fun z hz => absurd hz h
    rw [this]; exact MeasurableSet.univ

/-- **The pairs with the set `M` in the cells.** -/
def Sub (u : ℂ) (M : Set ℂ) : Set BankPair := ⋃ s : {s : Finset (ℚ × ℚ × ℚ) // M ⊆ Kc s}, ⋂ q ∈ s.val, Bal u q

theorem meas_Sub {u : ℂ} (hu : u ∈ H) (M : Set ℂ) : MeasurableSet (Sub u M) :=
  MeasurableSet.iUnion fun s => Finset.measurableSet_biInter _ fun q _ => meas_Bal hu q

/-! ### The cells of a round band -/

theorem Rnd.pole_out (h : Rnd K u Z X t) : pole ∉ Z.closed := fun hh => by
  exact N47_2Fin.pole_cdisc (h.band.2.2.1 hh)

/-- The rim is met by `bk` exactly as in the outward coordinates. -/
theorem mis_iff (M : Set ℂ) : Z ∈ Mis (bk u M) ↔ ∀ ξ ∈ M, ∀ x ∈ Z.rim, toOut u x ≠ pt ξ := by
  constructor
  · intro h ξ hξ x hx e
    have hb : x ∈ bk u M := ⟨ξ, hξ, e.symm⟩
    rcases hx with hx | hx
    exacts [Set.disjoint_left.1 (h .left) hx hb, Set.disjoint_left.1 (h .right) hx hb]
  · intro h s
    refine Set.disjoint_left.2 fun x hx hb => ?_
    obtain ⟨ξ, hξ, e⟩ := hb
    exact h ξ hξ x (by cases s; exacts [Or.inl hx, Or.inr hx]) e.symm

theorem conn_sub {C V : Set ℂ} (hC : IsPreconnected C) (hV : IsOpen V) (hfr : ∀ x ∈ C, x ∉ frontier V) (hne : (C ∩ V).Nonempty) : C ⊆ V := by
  refine hC.subset_left_of_subset_union (v := (closure V)ᶜ) hV isClosed_closure.isOpen_compl ?_ (fun x hx => ?_) hne
  · exact Set.disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)
  · by_cases h : x ∈ V
    · exact Or.inl h
    · exact Or.inr fun h' => hfr x hx (by rw [hV.frontier_eq]; exact ⟨h', h⟩)

/-- **A connected set off the rim with a point in the cells lies in the cells.** -/
theorem Rnd.conn_in (h : Rnd K u Z X t) {M : Set ℂ} (hc : IsPreconnected M) (hm : Z ∈ Mis (bk u M)) {ζ : ℂ} (hζ : ζ ∈ M) (h0 : ζ ∈ Ot u Z) : M ⊆ Ot u Z := by
  refine conn_sub hc (Ot_open h) (fun ξ hM hξ => ?_) ⟨ζ, hζ, h0⟩
  have hcl : IsClosed (toOut u '' Z.closed) :=
    (h.band.1.2.2.2.2.2.2.2.2.2.2.1.isCompact.image (N64_6Fin.out_cont h.hu)).isClosed
  have h1 : ξ ∈ closure (Ot u Z) := frontier_subset_closure hξ
  have h2 : pt ξ ∈ toOut u '' Z.closed := by
    have h3 : Ot u Z ⊆ pt ⁻¹' (toOut u '' Z.closed) := fun z hz => image_mono subset_union_left hz
    exact closure_minimal h3 (hcl.preimage OnePoint.continuous_coe) h1
  obtain ⟨x, hx, e⟩ := h2
  rcases hx with hx | hx
  · rw [(Ot_open h).frontier_eq] at hξ
    exact hξ.2 ⟨x, hx, e⟩
  · exact (mis_iff M).1 hm ξ hM x hx e

/-- **The cells and the outer component.** -/
theorem Rnd.off_iff (h : Rnd K u Z X t) {ζ : ℂ} (hr : ∀ x ∈ Z.rim, toOut u x ≠ pt ζ) : ζ ∈ Ot u Z ↔ Z ∉ Ou u ζ := by
  constructor
  · intro h1 h2
    obtain ⟨⟨s, h3, h4, h5⟩, h6⟩ := mem_iUnion.1 h2
    exact PI_low h.hu (Ot_H h (h.conn_in h5 h6 h3 h1 h4))
  · intro h1
    by_contra h2
    refine h1 ?_
    obtain ⟨x, e⟩ := out_surj h.hu (pt ζ)
    have hxc : x ∈ Z.closedᶜ := by
      rintro (hx | hx)
      exacts [h2 ⟨x, hx, e⟩, hr x hx e]
    set U : Set ℂ := {ξ | pt ξ ∈ toOut u '' Z.closedᶜ} with eU
    have hinj := N64_6Fin.out_injective h.hu
    have himg : toOut u '' Z.closedᶜ = (toOut u '' Z.closed)ᶜ := (image_compl_eq ⟨hinj, out_surj h.hu⟩)
    have hZc := h.band.1.2.2.2.2.2.2.2.2.2.2
    have hUo : IsOpen U := by
      rw [eU, himg]
      exact (hZc.1.isCompact.image (N64_6Fin.out_cont h.hu)).isClosed.isOpen_compl.preimage OnePoint.continuous_coe
    have hop : pt (cis (2*u.arg)) ∈ Z.closed := by
      refine Or.inr (Or.inl ?_)
      rw [← h.opening, ← (h.band.1.1 .left).2.2]
      exact N47_2Fin.run_mem _ ⟨zero_le_one, le_rfl⟩
    have hpole : ∀ y ∈ toOut u '' Z.closedᶜ, y ≠ pole := by
      rintro _ ⟨y, hy, rfl⟩ e'
      rw [← out_opening h.hu] at e'
      exact hy (hinj e' ▸ hop)
    have hUe : U = value '' (toOut u '' Z.closedᶜ) := by
      ext ξ
      constructor
      · intro hξ; exact ⟨_, hξ, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        show pt (value y) ∈ toOut u '' Z.closedᶜ
        rw [N17_2Chart.pt_value (hpole y hy)]; exact hy
    have hUc : IsPreconnected U := by
      rw [hUe]
      refine (hZc.2.1.isPreconnected.image _ (N64_6Fin.out_cont h.hu).continuousOn).image _ fun y hy => ?_
      exact (N46_2Fin.contAt_value (hpole y hy)).continuousWithinAt
    obtain ⟨s, s1, s2, s3, s4⟩ := exists_Kc hUo hUc (x₀ := PI u) ⟨pole, h.pole_out, out_pole h.hu⟩ (K := {ζ}) isCompact_singleton
      (singleton_subset_iff.2 ⟨x, hxc, e⟩)
    refine mem_iUnion.2 ⟨⟨s, s1 rfl, s4, s3⟩, (mis_iff _).2 fun ξ hξ y hy e' => ?_⟩
    obtain ⟨y', h3, h4⟩ := s2 hξ
    exact h3 (hinj (h4.trans e'.symm) ▸ Or.inr hy)

theorem ce_mem {q : ℚ × ℚ × ℚ} (h : (cb q).Nonempty) : ce q ∈ cb q := by
  obtain ⟨z, hz⟩ := h
  exact Metric.mem_closedBall_self (dist_nonneg.trans hz)

theorem Rnd.bal_iff (h : Rnd K u Z X t) (q : ℚ × ℚ × ℚ) : Z ∈ Bal u q ↔ cb q ⊆ Ot u Z := by
  constructor
  · intro h1
    rcases (cb q).eq_empty_or_nonempty with h0 | h0
    · rw [h0]; exact empty_subset _
    · obtain ⟨h2, h3⟩ := h1 h0
      have h4 := (h.off_iff ((mis_iff _).1 h2 _ (ce_mem h0))).2 h3
      exact h.conn_in (convex_closedBall _ _).isPreconnected h2 (ce_mem h0) h4
  · intro h1 h0
    have h2 : Z ∈ Mis (bk u (cb q)) := (mis_iff _).2 fun ξ hξ x hx e => by
      obtain ⟨y, hy, e'⟩ := h1 hξ
      have := N64_6Fin.out_injective h.hu (e.trans e'.symm)
      exact Set.disjoint_left.1 h.occ_rim hy (this ▸ hx)
    exact ⟨h2, (h.off_iff ((mis_iff _).1 h2 _ (ce_mem h0))).1 (h1 (ce_mem h0))⟩

/-- **Compact sets in the cells.** -/
theorem Rnd.sub_iff (h : Rnd K u Z X t) {M : Set ℂ} (hM : IsCompact M) : Z ∈ Sub u M ↔ M ⊆ Ot u Z := by
  constructor
  · intro h1
    obtain ⟨⟨s, hs⟩, h2⟩ := mem_iUnion.1 h1
    refine hs.trans (iUnion₂_subset fun q hq => (h.bal_iff q).1 (mem_iInter₂.1 h2 q hq))
  · intro h1
    obtain ⟨s, h2, h3⟩ : ∃ s : Finset (ℚ × ℚ × ℚ), M ⊆ Kc s ∧ ∀ q ∈ s, cb q ⊆ Ot u Z := by
      choose! q hq hq' using fun z (hz : z ∈ M) => N4_5ZQ.exists_cb (Ot_open h) (h1 hz)
      obtain ⟨F, hF, hF'⟩ := hM.elim_nhds_subcover (fun z => cb (q z)) hq
      refine ⟨F.image q, fun z hz => ?_, fun p hp => ?_⟩
      · obtain ⟨y, hy, h5⟩ := mem_iUnion₂.1 (hF' hz)
        exact mem_iUnion₂.2 ⟨q y, Finset.mem_image_of_mem q hy, h5⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
        exact hq' y (hF y hy)
    exact mem_iUnion.2 ⟨⟨s, h2⟩, mem_iInter₂.2 fun q hq => (h.bal_iff q).2 (h3 q hq)⟩

end IGBlueprint.Lib.N47_4Fin
