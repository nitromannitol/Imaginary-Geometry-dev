import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N17_2Root

/-!
# Node 17.2: raw gluing, the level relation `E32`, and the reversed trace

* `reverseLaw_trace`: the reversed law is carried by `closure half` (`exchange` maps `half` into
  itself).
* `E32 ε m = {Moves p.1 (ε/32) m ∨ fd ≤ ε}`: the level relation matched to the far cut
  `N17_2Far.exists_far_cut` (distance `ε/32`). Item 5 and the base case for `E32`.
* Raw pieces `piece q a b s = q (a + (b - a) s)`, and for raw curves:
  - `matchCost_le_of_pieces` (the gluing of `N17_2Glue.fd_le_of_pieces`);
  - `moves_succ_before`/`moves_succ_after` (step (d));
  - `step_raw`: the deterministic step of the induction.
  The chamber step reads curves through a chart, `c.map f = Curve.ofRaw (f ∘ c.rep)`, and
  `(c.part a b).map f = Curve.ofRaw (piece (f ∘ c.rep) a b)` (`part_map`); the parts of
  `c.map f` itself are reparametrized, so the induction works with these raw curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N17_2Raw

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.N17_2Moves
  IGBlueprint.Lib.N17_2Glue IGBlueprint.Lib.CoupledOn

attribute [local irreducible] sdist

/-! ### The reversed law stays in `closure half` -/

theorem exchange_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (((-1 : ℝ) : ℂ) * z⁻¹) := by
  show dilation (-1) (invert (pt z)) = _
  rw [SphereTopology.invert_pt_of_ne hz]
  rfl

theorem mapsTo_exchange_half : MapsTo exchange half half := by
  rintro _ ⟨z, hz, rfl⟩
  have hzi : 0 < z.im := hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hzi
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  show exchange (pt z) ∈ half
  rw [exchange_pt hz0]
  apply N17_2Chart.mem_half.2
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
  have e : -z.im / Complex.normSq z = -(z.im / Complex.normSq z) := neg_div _ _
  have := div_pos hzi hn
  rw [e]
  linarith

theorem mapsTo_exchange : MapsTo exchange (closure half) (closure half) :=
  mapsTo_exchange_half.closure N17_2Rev.continuous_exchange

theorem trace_rev_subset {c : Curve} {K : Set Sph} (hK : IsClosed K) (hc : c.trace ⊆ K) :
    c.rev.trace ⊆ K := by
  rw [N17_2Rev.rev_eq]
  exact N17_2Comp.trace_ofRaw_subset hK fun u => hc (rep_mem_trace c (unitInterval.symm u))

/-- **The reversed law is carried by `closure half`.** -/
theorem reverseLaw_trace (P : Measure Curve) (htr : ∀ᵐ c ∂P, c.trace ⊆ closure half) :
    ∀ᵐ c ∂(reverseLaw P), c.trace ⊆ closure half := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  show ∀ᵐ c ∂(P.map changeEnds), c.trace ⊆ closure half
  rw [ae_map_iff N17_2Rev.measurable_changeEnds.aemeasurable
    (isClosed_traceIn (K := closure half) isClosed_closure).measurableSet]
  filter_upwards [htr] with c hc
  exact N17_2Comp.trace_map_subset hK (trace_rev_subset isClosed_closure hc)
    N17_2Rev.continuous_exchange.continuousOn mapsTo_exchange isClosed_closure

/-! ### The level relation -/

/-- The closed relation of level `m`, with the movement threshold of the far cut. -/
def E32 (ε : ℝ) (m : ℕ) : Set (Curve × Curve) :=
  {p | Moves p.1 (ε / 32) m ∨ p.1.fd p.2 ≤ ε}

theorem isClosed_E32 (ε : ℝ) (m : ℕ) : IsClosed (E32 ε m) :=
  ((isClosed_moves (ε / 32) m).preimage continuous_fst).union
    (isClosed_le continuous_dist continuous_const)

/-- Item 5 for `E32`. -/
theorem couplings_of_coupledOn (Q P : Measure Curve) [IsProbabilityMeasure Q]
    (h : ∀ ε > 0, ∀ m : ℕ, CoupledOn (E32 ε m) Q P) :
    ∀ ε > 0, ∃ J : Measure (Curve × Curve), Coupling J Q P ∧
      J {p | ε < p.1.fd p.2} ≤ ENNReal.ofReal ε := by
  intro ε hε
  let s : ℕ → Set Curve := fun m => {c | Moves c (ε / 32) m}
  have hs : Antitone s := fun m m' hmm c hc => Moves_antitone c _ hmm hc
  have hinter : ⋂ m, s m = ∅ := by
    ext c
    simp only [s, mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
    exact exists_not_Moves c (by positivity)
  have ht := tendsto_measure_iInter_atTop (μ := Q)
    (fun m => (isClosed_moves (ε / 32) m).measurableSet.nullMeasurableSet) hs
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.1 ht) _ (ENNReal.ofReal_pos.2 hε)).exists
  obtain ⟨J, hJ, hJE⟩ := h ε hε m
  refine ⟨J, hJ, ?_⟩
  calc J {p | ε < p.1.fd p.2} ≤ J (Prod.fst ⁻¹' s m ∪ (E32 ε m)ᶜ) := by
        refine measure_mono fun p hp => ?_
        by_cases hmv : Moves p.1 (ε / 32) m
        · exact Or.inl hmv
        · right
          rintro (h' | h')
          · exact hmv h'
          · exact absurd h' (not_le.2 hp)
    _ ≤ J (Prod.fst ⁻¹' s m) + J (E32 ε m)ᶜ := measure_union_le _ _
    _ = Q (s m) := by
        rw [hJE, add_zero, ← Measure.map_apply measurable_fst
          (isClosed_moves (ε / 32) m).measurableSet, hJ.1]
    _ ≤ ENNReal.ofReal ε := hm

theorem reverseLaw_eq_of_coupledOn (P : Measure Curve) [IsProbabilityMeasure P]
    [IsProbabilityMeasure (reverseLaw P)]
    (h : ∀ ε > 0, ∀ m : ℕ, CoupledOn (E32 ε m) (reverseLaw P) P) : reverseLaw P = P :=
  N17_2Couple.reverseLaw_eq_of_couplings P (couplings_of_coupledOn _ _ h)

theorem coupledOn_zero (ε : ℝ) (μ ν : Measure Curve) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : CoupledOn (E32 ε 0) μ ν := by
  refine ⟨μ.prod ν, ⟨Measure.fst_prod, Measure.snd_prod⟩, ?_⟩
  have e : (E32 ε 0)ᶜ = ∅ := by
    ext p
    simp only [mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact Or.inl (moves_zero _ _)
  rw [e, measure_empty]

/-! ### Raw pieces and gluing -/

/-- The clamped time. -/
abbrev pr (x : ℝ) : unitInterval := projIcc 0 1 zero_le_one x

/-- The raw piece `s ↦ q (a + (b - a) s)`. -/
def piece (q : RawCurve) (a b : ℝ) : RawCurve :=
  ⟨fun s => q (pr (a + (b - a) * s)),
    q.continuous.comp (continuous_projIcc.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩

theorem piece_apply (q : RawCurve) (a b : ℝ) (s : unitInterval) :
    piece q a b s = q (pr (a + (b - a) * s)) := rfl

/-- **Raw gluing.** -/
theorem matchCost_le_of_pieces {p p' : RawCurve} {A : Set ℕ} {u v u' v' : ℕ → ℝ} {ε : ℝ}
    (hD : Data A u v) (hD' : Data A u' v')
    (hord : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (v i ≤ u j ↔ v' i ≤ u' j))
    (h : ∀ i ∈ A, matchCost (piece p (u i) (v i)) (piece p' (u' i) (v' i)) ≤ ε) :
    matchCost p p' ≤ ε := by
  refine le_of_forall_pos_le_add fun ξ hξ => ?_
  have hE : ∀ i, ∃ E : unitInterval ≃o unitInterval, i ∈ A →
      mc (piece p (u i) (v i)) (piece p' (u' i) (v' i)) E < ε + ξ := by
    intro i
    by_cases hi : i ∈ A
    · have h1 : matchCost (piece p (u i) (v i)) (piece p' (u' i) (v' i)) < ε + ξ := by
        have := h i hi
        linarith
      obtain ⟨E, hE⟩ := exists_mc_lt h1
      exact ⟨E, fun _ => hE⟩
    · exact ⟨OrderIso.refl _, fun h => absurd h hi⟩
  choose E hE using hE
  obtain ⟨e, he⟩ := exists_iso hD hD' hord E
  have hG : IsClosed {s : unitInterval | sdist (p s) (p' (e s)) ≤ ε + ξ} :=
    isClosed_le (continuous_sdist.comp (p.continuous.prodMk (p'.continuous.comp e.continuous)))
      continuous_const
  have hin : ∀ i ∈ A, ∀ s : unitInterval, (s : ℝ) ∈ Icc (u i) (v i) →
      sdist (p s) (p' (e s)) ≤ ε + ξ := by
    intro i hi s hs
    obtain ⟨-, hlt, -⟩ := hD.1 i hi
    have hba := sub_pos.2 hlt
    let σ : unitInterval := clamp (u i) (v i) s
    have hσ : (s : ℝ) = u i + (v i - u i) * σ := by
      have h1 : 0 ≤ (s - u i) / (v i - u i) := div_nonneg (by linarith [hs.1]) hba.le
      have h2 : (s - u i) / (v i - u i) ≤ 1 := by rw [div_le_one hba]; linarith [hs.2]
      simp only [σ, clamp, coe_projIcc, min_eq_right h2, max_eq_right h1]
      field_simp
      ring
    have hes := he i hi σ s hσ
    have e1 : piece p (u i) (v i) σ = p s := by
      rw [piece_apply, ← hσ]
      exact congrArg p (projIcc_val zero_le_one s)
    have e2 : piece p' (u' i) (v' i) (E i σ) = p' (e s) := by
      rw [piece_apply, ← hes]
      exact congrArg p' (projIcc_val zero_le_one (e s))
    have h1' := le_mc (piece p (u i) (v i)) (piece p' (u' i) (v' i)) (E i) σ
    rw [e1, e2] at h1'
    linarith [hE i hi]
  have hall : ∀ s : unitInterval, sdist (p s) (p' (e s)) ≤ ε + ξ := by
    intro s
    have hcl : s ∈ closure {s : unitInterval | ∃ i ∈ A, (s : ℝ) ∈ Icc (u i) (v i)} := by
      rw [Metric.mem_closure_iff]
      intro r hr
      have hs0 := s.2.1
      have hs1 := s.2.2
      obtain ⟨i, hi, x, ⟨hxa, hxb⟩, ⟨hxu, hxv⟩⟩ := hD.2.2 (max 0 (s - r / 2)) (min 1 (s + r / 2))
        (le_max_left _ _) (by
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          refine ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩) (min_le_left _ _)
      obtain ⟨hu0, -, hv1⟩ := hD.1 i hi
      refine ⟨⟨x, by linarith, by linarith⟩, ⟨i, hi, hxu.le, hxv.le⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have := lt_of_le_of_lt (le_max_right _ _) hxa
      have := lt_of_lt_of_le hxb (min_le_right _ _)
      constructor <;> simp only <;> linarith
    refine (closure_minimal ?_ hG) hcl
    intro s' hs'
    obtain ⟨i, hi, hs''⟩ := hs'
    exact hin i hi s' hs''
  calc matchCost p p' ≤ mc p p' e := matchCost_le_mc _ _ _
    _ ≤ ε + ξ := mc_le _ _ _ hall

/-! ### Movements of raw curves in windows -/

/-- Movements of a function `ℝ → Sph` at monotone times in `[lo, hi]`. -/
def Wr (F : ℝ → Sph) (lo hi δ : ℝ) (m : ℕ) : Prop :=
  ∃ t : Fin (2 * m) → ℝ, Monotone t ∧ (∀ j, lo ≤ t j ∧ t j ≤ hi) ∧
    ∀ i : Fin m, δ ≤ sdist (F (t ⟨2 * i.val, by omega⟩)) (F (t ⟨2 * i.val + 1, by omega⟩))

theorem Wr_one {F : ℝ → Sph} {lo hi a b δ : ℝ} (hlo : lo ≤ a) (hab : a ≤ b) (hhi : b ≤ hi)
    (h : δ ≤ sdist (F a) (F b)) : Wr F lo hi δ 1 := by
  refine ⟨fun j => if j.val = 0 then a else b, fun j k hjk => ?_, fun j => ?_, fun i => ?_⟩
  · have hjk' : j.val ≤ k.val := hjk
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hab
    · exfalso; omega
    · exact le_rfl
  · dsimp only
    split_ifs
    · exact ⟨hlo, hab.trans hhi⟩
    · exact ⟨hlo.trans hab, hhi⟩
  · have hi : i.val = 0 := by have := i.isLt; omega
    show δ ≤ sdist (F (if 2 * i.val = 0 then a else b)) (F (if 2 * i.val + 1 = 0 then a else b))
    simpa [hi] using h

theorem Wr_mono {F : ℝ → Sph} {lo hi lo' hi' δ : ℝ} {m : ℕ} (h : Wr F lo hi δ m) (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') : Wr F lo' hi' δ m := by
  obtain ⟨t, ht, hb, hd⟩ := h
  exact ⟨t, ht, fun j => ⟨hlo.trans (hb j).1, (hb j).2.trans hhi⟩, hd⟩

theorem Wr_concat {F : ℝ → Sph} {lo mid hi δ : ℝ} {m₁ m₂ : ℕ} (hlm : lo ≤ mid) (hmh : mid ≤ hi)
    (h₁ : Wr F lo mid δ m₁) (h₂ : Wr F mid hi δ m₂) : Wr F lo hi δ (m₁ + m₂) := by
  obtain ⟨t₁, ht₁, hb₁, hd₁⟩ := h₁
  obtain ⟨t₂, ht₂, hb₂, hd₂⟩ := h₂
  refine ⟨N17_2Window.cat t₁ t₂, fun j k hjk => ?_, fun j => ?_, fun i => ?_⟩
  · have hjk' : j.val ≤ k.val := hjk
    by_cases hj : j.val < 2 * m₁
    · rw [N17_2Window.cat_left t₁ t₂ j ⟨j.val, hj⟩ rfl]
      by_cases hk : k.val < 2 * m₁
      · rw [N17_2Window.cat_left t₁ t₂ k ⟨k.val, hk⟩ rfl]
        exact ht₁ (Fin.mk_le_mk.2 hjk')
      · rw [N17_2Window.cat_right t₁ t₂ k ⟨k.val - 2 * m₁, by have := k.isLt; omega⟩
          (by simp only; omega)]
        exact (hb₁ _).2.trans (hb₂ _).1
    · have hk : ¬ k.val < 2 * m₁ := by omega
      rw [N17_2Window.cat_right t₁ t₂ j ⟨j.val - 2 * m₁, by have := j.isLt; omega⟩
          (by simp only; omega),
        N17_2Window.cat_right t₁ t₂ k ⟨k.val - 2 * m₁, by have := k.isLt; omega⟩
          (by simp only; omega)]
      exact ht₂ (Fin.mk_le_mk.2 (by omega))
  · by_cases hj : j.val < 2 * m₁
    · rw [N17_2Window.cat_left t₁ t₂ j ⟨j.val, hj⟩ rfl]
      exact ⟨(hb₁ _).1, (hb₁ _).2.trans hmh⟩
    · rw [N17_2Window.cat_right t₁ t₂ j ⟨j.val - 2 * m₁, by have := j.isLt; omega⟩
        (by simp only; omega)]
      exact ⟨hlm.trans (hb₂ _).1, (hb₂ _).2⟩
  · by_cases hi : i.val < m₁
    · rw [N17_2Window.cat_left t₁ t₂ _ ⟨2 * i.val, by omega⟩ rfl,
        N17_2Window.cat_left t₁ t₂ _ ⟨2 * i.val + 1, by omega⟩ rfl]
      exact hd₁ ⟨i.val, hi⟩
    · have hi' : i.val - m₁ < m₂ := by have := i.isLt; omega
      rw [N17_2Window.cat_right t₁ t₂ _ ⟨2 * (i.val - m₁), by omega⟩ (by simp only; omega),
        N17_2Window.cat_right t₁ t₂ _ ⟨2 * (i.val - m₁) + 1, by omega⟩ (by simp only; omega)]
      exact hd₂ ⟨i.val - m₁, hi'⟩

theorem moves_of_Wr {q : RawCurve} {δ : ℝ} {m : ℕ} (h : Wr (fun x => q (pr x)) 0 1 δ m) :
    moves q δ m := by
  obtain ⟨t, ht, hb, hd⟩ := h
  refine ⟨fun j => ⟨t j, hb j⟩, fun j k hjk => ht hjk, fun i => ?_⟩
  have hpr : ∀ j, pr (t j) = ⟨t j, hb j⟩ := fun j => projIcc_of_mem zero_le_one (hb j)
  have := hd i
  simp only [hpr] at this
  exact this

theorem Wr_of_moves_piece {q : RawCurve} {u v δ : ℝ} {m : ℕ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) (h : moves (piece q u v) δ m) : Wr (fun x => q (pr x)) u v δ m := by
  obtain ⟨t, ht, hd⟩ := h
  have hvu : 0 ≤ v - u := sub_nonneg.2 huv
  refine ⟨fun j => u + (v - u) * t j, fun j k hjk => ?_, fun j => ⟨?_, ?_⟩, fun i => hd i⟩
  · have h1 : ((t j : unitInterval) : ℝ) ≤ t k := ht hjk
    show u + (v - u) * t j ≤ u + (v - u) * t k
    have := mul_le_mul_of_nonneg_left h1 hvu
    linarith
  · exact le_add_of_nonneg_right (mul_nonneg hvu (t j).2.1)
  · have := mul_le_of_le_one_right hvu (t j).2.2
    linarith

/-- **Step (d) for raw curves, piece after the extra movement.** -/
theorem moves_succ_before {q : RawCurve} {a b u v δ : ℝ} {m : ℕ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hδ : δ ≤ sdist (q (pr a)) (q (pr b)))
    (h : moves (piece q u v) δ m) : moves q δ (m + 1) := by
  have h1 : Wr (fun x => q (pr x)) 0 u δ 1 := Wr_one ha hab hbu hδ
  have h2 := Wr_of_moves_piece (ha.trans (hab.trans hbu)) huv hv h
  have h3 := Wr_concat (ha.trans (hab.trans hbu)) huv h1 h2
  rw [Nat.add_comm]
  exact moves_of_Wr (Wr_mono h3 le_rfl hv)

/-- **Step (d) for raw curves, piece before the extra movement.** -/
theorem moves_succ_after {q : RawCurve} {a b u v δ : ℝ} {m : ℕ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hva : v ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hδ : δ ≤ sdist (q (pr a)) (q (pr b)))
    (h : moves (piece q u v) δ m) : moves q δ (m + 1) := by
  have h1 := Wr_of_moves_piece hu huv (hva.trans (hab.trans hb)) h
  have h2 : Wr (fun x => q (pr x)) v 1 δ 1 := Wr_one hva hab hb hδ
  have h3 := Wr_concat huv (hva.trans (hab.trans hb)) h1 h2
  exact moves_of_Wr (Wr_mono h3 hu le_rfl)

/-- **The deterministic step.** Pieces on either side of a cut time `t`, each moving `m` times or
`ε`-close to its partner, give `m + 1` movements or `ε`-closeness of the whole raw curves, when the
cut point is `δ`-far from both ends. -/
theorem step_raw {q q' : RawCurve} {A : Set ℕ} {u v u' v' : ℕ → ℝ} {ε δ : ℝ} {m : ℕ}
    (hD : Data A u v) (hD' : Data A u' v')
    (hord : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (v i ≤ u j ↔ v' i ≤ u' j))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hside : ∀ i ∈ A, v i ≤ t ∨ t ≤ u i)
    (hfar0 : δ ≤ sdist (q (pr 0)) (q (pr t))) (hfar1 : δ ≤ sdist (q (pr t)) (q (pr 1)))
    (hp : ∀ i ∈ A, moves (piece q (u i) (v i)) δ m ∨
      matchCost (piece q (u i) (v i)) (piece q' (u' i) (v' i)) ≤ ε) :
    moves q δ (m + 1) ∨ matchCost q q' ≤ ε := by
  by_cases h : ∃ i ∈ A, moves (piece q (u i) (v i)) δ m
  · left
    obtain ⟨i, hi, hm⟩ := h
    obtain ⟨hu0, huv, hv1⟩ := hD.1 i hi
    rcases hside i hi with hvt | htu
    · exact moves_succ_after hu0 huv.le hvt ht1 le_rfl hfar1 hm
    · exact moves_succ_before le_rfl ht0 htu huv.le hv1 hfar0 hm
  · right
    push_neg at h
    exact matchCost_le_of_pieces hD hD' hord fun i hi => (hp i hi).resolve_left (h i hi)

/-! ### Curves read in a chart -/

theorem part_map {c : Curve} {f : SphereMap} {K : Set Sph} (hK : IsCompact K) (hc : c.trace ⊆ K)
    (hf : ContinuousOn f K) (a b : ℝ) :
    (c.part a b).map f =
      Curve.ofRaw (piece (comp f c.rep hf fun u => hc (rep_mem_trace c u)) a b) := by
  have hp : ∀ s, partRaw c a b s ∈ K := fun s => by
    rw [partRaw_apply, N17_2Window.run_eq]
    exact hc (rep_mem_trace c _)
  rw [part_eq, map_ofRaw hK hp hf]
  congr 1
  ext s
  show f (partRaw c a b s) = f (c.rep (pr (a + (b - a) * s)))
  rw [partRaw_apply, N17_2Window.run_eq]

theorem Moves_map_iff {c : Curve} {f : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hc : c.trace ⊆ K) (hf : ContinuousOn f K) (δ : ℝ) (m : ℕ) :
    Moves (c.map f) δ m ↔ moves (comp f c.rep hf fun u => hc (rep_mem_trace c u)) δ m := by
  rw [map_eq hK hc hf]
  exact Moves_iff _ δ m

theorem fd_map {c c' : Curve} {f : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hc : c.trace ⊆ K) (hc' : c'.trace ⊆ K) (hf : ContinuousOn f K) :
    (c.map f).fd (c'.map f) = matchCost (comp f c.rep hf fun u => hc (rep_mem_trace c u))
      (comp f c'.rep hf fun u => hc' (rep_mem_trace c' u)) := by
  rw [map_eq hK hc hf, map_eq hK hc' hf, fd_ofRaw]

theorem comp_pr {c : Curve} {f : SphereMap} {K : Set Sph} (hf : ContinuousOn f K)
    (hc : c.trace ⊆ K) (x : ℝ) :
    comp f c.rep hf (fun u => hc (rep_mem_trace c u)) (pr x) = f (c.run x) := by
  rw [N17_2Window.run_eq]
  rfl

end IGBlueprint.Lib.N17_2Raw
