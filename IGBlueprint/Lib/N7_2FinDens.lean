import IGBlueprint.Lib.N7_2FinAvoid
import IGBlueprint.Lib.N15_3Good

/-!
# Node 7.2: the density of one word against another, in side derivatives and ratios

`dE k c S σ τ` is the exponent, up to a constant, of the density of the word with partial sums `τ`
against the word with partial sums `σ`, for `σ` and `τ` equal at the first and the last value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {k : ℝ} {S : Shp} {σ τ : Vals S}

/-- The exponent of one shore. -/
def tE (k : ℝ) (c : Curve) (S : Shp) (s : Side) (σ : Vals S) : ℝ :=
  lamE k c (S.x s) (σ s) + upsE k c s (S.x s) (σ s) + cstE k (S.x s) (σ s)

/-- The exponent of the density. -/
def dE (k : ℝ) (c : Curve) (S : Shp) (σ τ : Vals S) : ℝ :=
  (tE k c S .left τ - tE k c S .left σ) + (tE k c S .right τ - tE k c S .right σ)

theorem ellS_word (hk : k ≠ 0) {c : Curve} {ι : Type} [Fintype ι] {s : Side}
    (e : Fin (S.n s + 1) ≃ ι) {x ρ ρ' : ι → ℝ} (hx : ∀ j, x (e j) = S.posn s j)
    (hρ : ∀ j, ρ (e j) = Shp.wgt (σ s) j) (hρ' : ∀ j, ρ' (e j) = Shp.wgt (τ s) j)
    (h0 : σ s 0 = τ s 0) (hN : Nrm c s ∨ σ s = τ s) :
    ellS k s x ρ ρ' c = tE k c S s τ - tE k c S s σ := by
  rcases hN with hN | hN
  · have key : ∀ (υ : Vals S), phiE k (Shp.wgt (υ s)) (fun j => gS c s (S.posn s j))
        (fun j => deriv (gS c s) (S.posn s j)) =
        hExponent k (υ s 0) * Real.log (deriv (gS c s) (S.posn s 0)) + tE k c S s υ := fun υ =>
      phiE_eq hk hN (S.mem s) (S.mono s) (υ s) _ _ (by simp [Shp.posn, hN.zero])
        (fun i => by simp [Shp.posn]) fun i => by simp [Shp.posn]
    have e1 : ellS k s x ρ ρ' c = phiE k (Shp.wgt (τ s)) (fun j => gS c s (S.posn s j))
        (fun j => deriv (gS c s) (S.posn s j)) - phiE k (Shp.wgt (σ s))
        (fun j => gS c s (S.posn s j)) (fun j => deriv (gS c s) (S.posn s j)) := by
      unfold ellS
      rw [blkE_eq, phiE_equiv e k ρ', phiE_equiv e k ρ]
      have a1 : ρ ∘ e = Shp.wgt (σ s) := funext hρ
      have a2 : ρ' ∘ e = Shp.wgt (τ s) := funext hρ'
      rw [a1, a2]
      have a3 : (fun i => (pk c s).realInv (x i)) ∘ e = fun j => gS c s (S.posn s j) :=
        funext fun j => by simp only [Function.comp_apply, hx, gS]
      have a4 : (fun i => deriv (pk c s).realInv (x i)) ∘ e =
          fun j => deriv (gS c s) (S.posn s j) :=
        funext fun j => by simp only [Function.comp_apply, hx, gS]
      rw [a3, a4]
    rw [e1, key, key, h0]
    ring
  · have : ρ = ρ' := funext fun i => by
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [hρ, hρ', hN]
    rw [← this, ellS_same]
    simp only [tE, hN, sub_self]

/-- **The density in terms of side derivatives and ratios.** -/
theorem ell_word (hk : k ≠ 0) (h0 : ∀ s, σ s 0 = τ s 0) :
    ∃ κ : ℝ, ∀ c : Curve, (∀ s, Nrm c s ∨ σ s = τ s) →
      ell k (S.same σ τ) c = Real.exp (dE k c S σ τ + κ) := by
  refine ⟨-lg0 k (wts (S.word σ)) (S.same σ τ).wts' (pos (S.word σ)), fun c hN => ?_⟩
  unfold ell dE
  have h1 : ellS k .left (S.word σ).xL (S.word σ).ρL (S.same σ τ).ρL' c = _ :=
    ellS_word hk (finCongr (S.length_side σ .left)) (S.xL_eq σ) (S.ρL_eq σ) (S.ρL'_eq σ τ)
      (h0 .left) (hN .left)
  have h2 : ellS k .right (S.word σ).xR (S.word σ).ρR (S.same σ τ).ρR' c = _ :=
    ellS_word hk (finCongr (S.length_side σ .right)) (S.xR_eq σ) (S.ρR_eq σ) (S.ρR'_eq σ τ)
      (h0 .right) (hN .right)
  rw [h1, h2, sub_eq_add_neg]

/-! ### The avoidance events -/

theorem measurableSet_av (s : Side) :
    MeasurableSet {c : Curve | Disjoint c.trace s.physicalRay} := by
  have e : {c : Curve | Disjoint c.trace s.physicalRay} = ⋂ n : ℕ, {c : Curve |
      Disjoint c.trace (realPt '' ((fun x => s.sign * x) '' Icc (1 / ((n : ℝ) + 1)) (n + 1)))} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · refine fun h n => h.mono_right (image_mono ?_)
      rintro _ ⟨x, hx, rfl⟩
      have : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      show 0 < s.sign * (s.sign * x)
      rwa [← mul_assoc, N6_6Pocket.sign_mul_self, one_mul]
    · intro h
      refine Set.disjoint_right.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : 0 < s.sign * x := hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'
      obtain ⟨m, hm⟩ := exists_nat_gt (s.sign * x)
      refine Set.disjoint_right.1 (h (max n m)) ⟨x, ⟨s.sign * x, ⟨?_, ?_⟩, ?_⟩, rfl⟩
      · refine le_trans ?_ hn.le
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by omega : n + 1 ≤ max n m + 1))
      · have : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
        linarith
      · show s.sign * (s.sign * x) = x
        rw [← mul_assoc, N6_6Pocket.sign_mul_self, one_mul]
  rw [e]
  refine MeasurableSet.iInter fun n => N15_3P.measurableSet_disjoint ?_
  exact ((isCompact_Icc.image (by fun_prop)).image N6_6.isEmbedding_realPt.continuous)

/-- The curves to `pole` avoiding the shores in `R`. -/
def avS (R : Side → Prop) : Set Curve :=
  {c | c.finish = pole ∧ ∀ s, R s → Disjoint c.trace s.physicalRay}

theorem measurableSet_avS (R : Side → Prop) : MeasurableSet (avS R) := by
  have e : avS R = {c : Curve | c.run 1 = pole} ∩
      ⋂ s : Side, {c : Curve | R s → Disjoint c.trace s.physicalRay} := by
    ext c; simp only [avS, Curve.finish, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  have hbs : BorelSpace Sph := PathMeasurable.sph_borel
  have hct : Countable Side := by
    have : Finite Side := Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right)
      (by intro s; cases s; exacts [⟨true, rfl⟩, ⟨false, rfl⟩])
    infer_instance
  refine ((N1_1.measurable_run 1) (isClosed_singleton (x := pole)).measurableSet).inter
    (MeasurableSet.iInter fun s => ?_)
  by_cases h : R s
  · simpa [h] using measurableSet_av s
  · simp [h]

/-- **The density of the word `τ` against the word `σ` on an avoidance event.** -/
theorem dens (hko : ordinary k) (hσ : ∀ s j, -2 < σ s j) (h0 : ∀ s, σ s 0 = τ s 0)
    (h1 : ∀ s, σ s (Fin.last _) = τ s (Fin.last _)) {R : Side → Prop}
    (hR : ∀ s, σ s ≠ τ s → R s) :
    ∃ κ : ℝ, AEMeasurable ((avS R).indicator fun c => Real.exp (dE k c S σ τ + κ))
        (chordal k (S.word σ)) ∧
      ∀ A, MeasurableSet A → chordal k (S.word τ) (A ∩ avS R) =
        ∫⁻ c in A ∩ avS R, ENNReal.ofReal (Real.exp (dE k c S σ τ + κ)) ∂chordal k (S.word σ) := by
  obtain ⟨κ, hκ⟩ := ell_word (S := S) (k := k) hko.1.ne' h0
  have hL : (S.word σ).ρL ≠ (S.same σ τ).ρL' → σ .left ≠ τ .left := fun h he => h (funext fun i => by
    obtain ⟨j, rfl⟩ := (finCongr (S.length_side σ .left)).surjective i
    rw [S.ρL_eq, S.ρL'_eq, he])
  have hR' : (S.word σ).ρR ≠ (S.same σ τ).ρR' → σ .right ≠ τ .right := fun h he =>
    h (funext fun i => by
      obtain ⟨j, rfl⟩ := (finCongr (S.length_side σ .right)).surjective i
      rw [S.ρR_eq, S.ρR'_eq, he])
  obtain ⟨hm, hA⟩ := density (C := avS R) hko (S.legal hσ) (S.ready fun s => (h0 s) ▸ hσ s 0)
    (S.same σ τ)
    (S.stat (finCongr (S.length_side σ .left)) (S.xL_eq σ) (S.ρL_eq σ) (S.ρL'_eq σ τ)
      (h0 .left) (h1 .left))
    (S.stat (finCongr (S.length_side σ .right)) (S.xR_eq σ) (S.ρR_eq σ) (S.ρR'_eq σ τ)
      (h0 .right) (h1 .right)) (measurableSet_avS R) (fun c hc => hc.1)
    (fun h c hc => hc.2 .left (hR _ (hL h))) (fun h c hc => hc.2 .right (hR _ (hR' h)))
  have hae : ∀ᵐ c ∂chordal k (S.word σ), c ∈ avS R →
      ell k (S.same σ τ) c = Real.exp (dE k c S σ τ + κ) := by
    filter_upwards [ae_nrm hko (S.legal hσ)] with c hc hcR
    refine hκ c fun s => ?_
    by_cases h : σ s = τ s
    · exact .inr h
    · exact .inl (hc s (hcR.2 s (hR s h)))
  refine ⟨κ, hm.congr ?_, fun A hAm => ?_⟩
  · filter_upwards [hae] with c hc
    by_cases h : c ∈ avS R
    · rw [indicator_of_mem h, indicator_of_mem h, hc h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  · rw [hA A hAm]
    refine setLIntegral_congr_fun_ae (hAm.inter (measurableSet_avS R)) ?_
    filter_upwards [hae] with c hc h
    rw [hc h.2]

/-- **The density of the whole law**, when both words avoid the shores of `R`. -/
theorem dens_full (hko : ordinary k) (hσ : ∀ s j, -2 < σ s j) (h0 : ∀ s, σ s 0 = τ s 0)
    (h1 : ∀ s, σ s (Fin.last _) = τ s (Fin.last _)) {R : Side → Prop}
    (hR : ∀ s, σ s ≠ τ s → R s) (hs : ∀ᵐ c ∂chordal k (S.word σ), c ∈ avS R)
    (ht : ∀ᵐ c ∂chordal k (S.word τ), c ∈ avS R) :
    ∃ κ : ℝ, AEMeasurable (fun c => Real.exp (dE k c S σ τ + κ)) (chordal k (S.word σ)) ∧
      chordal k (S.word τ) = (chordal k (S.word σ)).withDensity fun c =>
        ENNReal.ofReal (Real.exp (dE k c S σ τ + κ)) := by
  obtain ⟨κ, hm, hA⟩ := dens hko hσ h0 h1 hR
  refine ⟨κ, hm.congr (hs.mono fun c hc => indicator_of_mem hc _), Measure.ext fun A hAm => ?_⟩
  rw [withDensity_apply _ hAm]
  have e1 : chordal k (S.word τ) A = chordal k (S.word τ) (A ∩ avS R) :=
    measure_congr (ht.mono fun c hc => propext ⟨fun h => ⟨h, hc⟩, fun h => h.1⟩)
  have e2 : (A ∩ avS R : Set Curve) =ᵐ[chordal k (S.word σ)] A :=
    hs.mono fun c hc => propext ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩
  rw [e1, hA A hAm, setLIntegral_congr e2]

end IGBlueprint.Lib.N7_2Fin
