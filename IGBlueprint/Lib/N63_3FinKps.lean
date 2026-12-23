import IGBlueprint.Lib.N63_3FinKtk

/-!
# Node 63.3: a plane ray follows a copy

`win_ev`, `thr_fol`: from an arc through a time to a common parametrization. `Hos.near`: near each inner time a copy is a piece of one ray of the list, unless
it is against the wall there. **`copyStep_of`**: the step `CopyStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N63_1Fin (Pw_facts cvd_near cvd_fol fol_mat)
open IGBlueprint.Lib.N28_4Fin (Nice Ridge crv pos)
open IGBlueprint.Lib.N28_2Fin (Fol)

section Win

variable {A : Curve} {F : SphereMap} {r : ℝ}

/-- The values of the curve in the chart. -/
def gv (A : Curve) (F : SphereMap) (t : ℝ) : ℂ := value (F (A.run t))

/-- **Near an inner time** the values are finite, continuous and injective. -/
theorem win_ev (hr : r ∈ Ioo (0 : ℝ) 1) (hi : InjOn A.run (Ico 0 1)) (hA : ∀ t ∈ Icc (0:ℝ) 1, A.run t ∈ closure half) (hF : ContinuousOn F (closure half))
    (hf : F (A.run r) ≠ pole) (hN : ∃ N ∈ 𝓝 (A.run r), InjOn F (N ∩ closure half)) :
    ∃ ε > 0, ∀ p q, r - ε < p → q < r + ε → Icc p q ⊆ Ioo 0 1 ∧ (∀ t ∈ Icc p q, F (A.run t) = pt (gv A F t)) ∧ ContinuousOn (gv A F) (Icc p q) ∧
      InjOn (gv A F) (Icc p q) := by
  obtain ⟨N, hN, hNi⟩ := hN
  have h01 : Ioo (0:ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
  have hc : ContinuousOn (fun t => F (A.run t)) (Icc 0 1) := hF.comp (N17_2Window.continuous_run A).continuousOn hA
  have h1 : ∀ᶠ t in 𝓝 r, A.run t ∈ N := (N17_2Window.continuous_run A).continuousAt.eventually hN
  have h2 : ∀ᶠ t in 𝓝 r, F (A.run t) ≠ pole := (hc.continuousAt (Icc_mem_nhds hr.1 hr.2)).eventually (isOpen_ne.mem_nhds hf)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and (Ioo_mem_nhds hr.1 hr.2)))
  rw [Real.ball_eq_Ioo] at h3
  refine ⟨ε, hε, fun p q hp hq => ?_⟩
  have h4 : ∀ t ∈ Icc p q, A.run t ∈ N ∧ F (A.run t) ≠ pole ∧ t ∈ Ioo (0:ℝ) 1 := fun t ht => h3 t ⟨hp.trans_le ht.1, ht.2.trans_lt hq⟩
  have h5 : ∀ t ∈ Icc p q, F (A.run t) = pt (gv A F t) := fun t ht => by
    have h6 := (h4 t ht).2.1
    unfold gv
    generalize F (A.run t) = v at *
    induction v using OnePoint.rec with
    | infty => exact absurd rfl h6
    | coe v => rfl
  refine ⟨fun t ht => (h4 t ht).2.2, h5, fun t ht => ?_, fun t ht t' ht' e => ?_⟩
  · refine ContinuousAt.comp_continuousWithinAt (g := value) (f := fun t => F (A.run t)) ?_ ((hc.mono fun t ht => h01 (h4 t ht).2.2) t ht)
    show ContinuousAt value (F (A.run t))
    rw [h5 t ht]; exact SphereRiemann.continuousAt_value _
  · have h6 : F (A.run t) = F (A.run t') := by rw [h5 t ht, h5 t' ht', e]
    have h7 := hNi ⟨(h4 t ht).1, hA t (h01 (h4 t ht).2.2)⟩ ⟨(h4 t' ht').1, hA t' (h01 (h4 t' ht').2.2)⟩ h6
    exact hi (Ioo_subset_Ico_self (h4 t ht).2.2) (Ioo_subset_Ico_self (h4 t' ht').2.2) h7

variable {y : ℝ → ℂ} {z : ℂ}

/-- **An arc through a time** gives a common parametrization on both sides. -/
theorem thr_fol (hR : Ridge y z) (hF : ContinuousOn F (closure half)) (hA : A.trace ⊆ closure half) {ε : ℝ} (hε : 0 < ε)
    (H : ∀ p q, r - ε < p → q < r + ε → Icc p q ⊆ Ioo 0 1 ∧ (∀ t ∈ Icc p q, F (A.run t) = pt (gv A F t)) ∧ ContinuousOn (gv A F) (Icc p q) ∧
      InjOn (gv A F) (Icc p q)) (h : A.throughVisit r F (crv y z)) : ∃ a b, a < r ∧ r < b ∧ r - ε < a ∧ b < r + ε ∧ ∃ τ, Fol (gv A F) y a b τ := by
  obtain ⟨p, hp, q, hq, h⟩ := h
  set a := max p (r - ε/2) with ha
  set b := min q (r + ε/2) with hb
  have a1 : a < r := max_lt hp.2 (by linarith)
  have b1 : r < b := lt_min hq.1 (by linarith)
  have a2 : r - ε < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have b2 : b < r + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨-, h1, h2, h3⟩ := H a b a2 b2
  have h4 : ((A.part a b).map F).subarc ((A.part p q).map F) := by
    refine N60_1Fin.subarc_map (part_sub A (le_max_left _ _) (a1.trans b1).le (min_le_left _ _) (hp.2.trans hq.1)) (hF.mono ?_)
    exact (N30_1Subparts.trace_part_subset hp.1 (hp.2.trans hq.1).le hq.2).trans hA
  obtain ⟨σ, hσ⟩ := cvd_fol hR (a1.trans b1) h1 h2 h3 (N63_1Fin.subarc_trans h4 h) (u' := (a + r)/2) (v' := (r + b)/2) (by linarith) (by linarith)
  exact ⟨_, _, by linarith, by linarith, by linarith, by linarith, σ, hσ⟩

end Win

variable {S : Set Sample} {d : Host} {u : ℂ} {s : Side} {j : ℕ}

namespace Hos

variable (h : Hos S d u s)
include h

/-- **Near an inner time a copy is a piece of one ray of the list**, unless it is against the wall. -/
theorem near {E : ℕ → Side → PlaneRay} (hE : ∀ i s, Nice (E i s) ∧ ∃ n : ℤ, d.b.ray i s = ((E i s).addIndex n).sequence) (hj : j ≤ (arr d u s).turns)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hag : ¬ Agn (arr d u s) (j + 1 + r)) :
    ∃ i a b, a < r ∧ r < b ∧ Icc a b ⊆ Ioo 0 1 ∧
      (∀ t ∈ Icc a b, d.outC (nmap (arr d u s) j ((nrun (arr d u s) j).run t)) = pt (gv (nrun (arr d u s) j) (d.outC ∘ nmap (arr d u s) j) t)) ∧
      ∃ τ, Fol (gv (nrun (arr d u s) j) (d.outC ∘ nmap (arr d u s) j)) (pos (E i s) (d.b.label i)) a b τ := by
  obtain ⟨X, H⟩ := h.lan.str j hj
  replace H : Str (dual d.K) S (nwrd (arr d u s) j) (nlyr (arr d u s) j) (nrun (arr d u s) j) X := H
  have hlc : ∀ i, d.b.arm i s = crv (pos (E i s) (d.b.label i)) (d.b.label i) := fun i => by
    obtain ⟨nE, n, hn⟩ := hE i s
    show planeBranch _ (d.b.ray i s) = _
    rw [hn]; exact N48_1Fin.branch_eq nE n
  have hi : InjOn (nrun (arr d u s) j).run (Ico 0 1) := by rw [← H.path]; exact H.good.inj
  have hA : (nrun (arr d u s) j).trace ⊆ closure half := by rw [← H.path]; exact H.good.upper
  have hA' : ∀ t ∈ Icc (0:ℝ) 1, (nrun (arr d u s) j).run t ∈ closure half := fun t ht => hA ⟨t, ht, rfl⟩
  have hF := h.cont j
  have hne : (nrun (arr d u s) j).run r ≠ pole := by rw [← H.path]; exact H.good.finite r ⟨hr.1.le, hr.2⟩
  rcases N5_2Fin.closure_half_cases' (hA' r ⟨hr.1.le, hr.2.le⟩) with hin | hin | ⟨x, hx⟩
  · obtain ⟨z, -, hz⟩ := h.fin j hin
    obtain ⟨ε, hε, HW⟩ := win_ev hr hi hA' hF (fun e => OnePoint.coe_ne_infty _ (hz.trans e)) ⟨half, N36_2Fin.open_half.mem_nhds hin, (h.inj j).mono inter_subset_left⟩
    obtain ⟨h0, h1, h2, h3⟩ := HW (r - ε/2) (r + ε/2) (by linarith) (by linarith)
    have hC := h.cop j hj
    rw [show (fun i => d.b.arm i s) = fun i => crv (pos (E i s) (d.b.label i)) (d.b.label i) from funext hlc] at hC
    obtain ⟨i, a, b, a1, a2, b1, b2, τ, hτ⟩ := cvd_near (fun i => (hE i s).1.ridge _) hC (h0 ⟨le_rfl, by linarith⟩).1.le (h0 ⟨by linarith, le_rfl⟩).2.le h1 h2 h3
      ⟨by linarith, by linarith⟩ hin
    have hsub : Icc a b ⊆ Icc (r - ε/2) (r + ε/2) := Icc_subset_Icc a1.le b2.le
    exact ⟨i, a, b, a2, b1, hsub.trans h0, fun t ht => h1 t (hsub ht), τ, hτ⟩
  · exact absurd hin hne
  · obtain ⟨⟨i, hi'⟩, hf, hN⟩ := h.con H hj hr hx hag
    obtain ⟨ε, hε, HW⟩ := win_ev hr hi hA' hF (by rw [hx]; exact hf) (by rw [hx]; exact hN)
    rw [hlc i] at hi'
    obtain ⟨a, b, a1, b1, a2, b2, τ, hτ⟩ := thr_fol ((hE i s).1.ridge _) hF hA hε HW hi'
    obtain ⟨h0, h1, -, -⟩ := HW a b a2 b2
    exact ⟨i, a, b, a1, b1, h0, h1, τ, hτ⟩

end Hos

/-- The completion on the copy `j`. -/
theorem zr_cop (a : Arrival) (j : ℕ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : zr a (j + 1 + r) = nmap a j ((nrun a j).run r) := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h1 : num (j + 1 + r) = j := by
    have : ⌈(j + 1 + r : ℝ)⌉₊ = j + 2 := by
      rw [Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> linarith [hr.1, hr.2]
    unfold num; omega
  unfold zr
  rw [ite_eq_right (by linarith [hr.1]), h1]
  congr 2; ring

/-- **The step `CopyStep`**, from the regular landing. -/
theorem copyStep_of (R25 : N43_2Fin.R25.Repaired25_6) : CopyStep := by
  intro I u hu
  obtain ⟨S, hS⟩ := hos_host R25 I hu
  refine every_mono hS fun d _ H s => ?_
  intro a j hj t ht hag l v₀ harr
  have h := H s
  obtain ⟨E, hE, hCR⟩ := h.rys
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ioo (0:ℝ) 1, t = j + 1 + r := ⟨t - (j+1), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  obtain ⟨i, a₀, b₀, ha, hb, h01, hg, τ, hτ⟩ := h.near hE hj hr hag
  obtain ⟨-, T₀, hT₀, t₀, φ, A⟩ := harr
  have hl : ∀ x, Ps (ray d l s) x = pt (pos (E l s) (d.b.label l) x) := fun x => by
    obtain ⟨nE, n, hn⟩ := hE l s
    show pt ((N63_1Fin.Pw d l s).pos x) = _
    rw [(Pw_facts nE hn).1]
  have hz : ∀ q ∈ Icc a₀ b₀, (d.outC ∘ zr a) (j + 1 + q) = pt (gv (nrun a j) (d.outC ∘ nmap a j) q) := fun q hq => by
    show d.outC (zr a (j + 1 + q)) = _
    rw [zr_cop a j ⟨(h01 hq).1, (h01 hq).2.le⟩]; exact hg q hq
  -- the arriving ray in the parameter of the copy
  set c := max a₀ (T₀ - (j + 1)) with hc
  have c1 : c < r := max_lt ha (by linarith)
  have hm : ∀ q ∈ Icc c r, j + 1 + q ∈ Icc T₀ (j + 1 + r) := fun q hq => ⟨by linarith [hq.1, le_max_right a₀ (T₀ - (j + 1))], by linarith [hq.2]⟩
  have hσ : Fol (gv (nrun a j) (d.outC ∘ nmap a j)) (pos (E l s) (d.b.label l)) c r fun q => φ (j + 1 + q) := by
    refine ⟨A.cont.comp (by fun_prop) hm, fun q hq q' hq' h => A.mono (hm q hq) (hm q' hq') (by linarith), fun q hq => ?_⟩
    have e1 := A.eq _ (hm q hq)
    rw [hl, hz q ⟨(le_max_left _ _).trans hq.1, hq.2.trans hb.le⟩] at e1
    exact (OnePoint.coe_injective e1).symm
  obtain ⟨ρ, h1, h2⟩ := fol_mat ((hE l s).1.ridge _) ((hE i s).1.ridge _) (fun x y hxy => hCR l i s x y hxy) hσ hτ c1 ha hb
  have h3 := N28_4Fin.Fol.eqOn ((hE l s).1.ridge _).arc (h2.mono' le_rfl hb.le) hσ h1 c1.le ⟨c1.le, le_rfl⟩
  have h4 : ρ r = v₀ := h3.trans A.hi
  have hm' : ∀ q ∈ Icc (j + 1 + r) (j + 1 + b₀), q - (j + 1) ∈ Icc c b₀ := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  refine ⟨j + 1 + b₀, by linarith, _, fun q => ρ (q - (j + 1)), h2.cont.comp (by fun_prop) hm', fun q hq q' hq' h => h2.mono (hm' q hq) (hm' q' hq') (by linarith),
    ?_, rfl, fun q hq => ?_⟩
  · show ρ (j + 1 + r - (j + 1)) = v₀
    rw [add_sub_cancel_left]; exact h4
  · have h5 := hm' q hq
    have h6 := hz (q - (j + 1)) ⟨(le_max_left _ _).trans h5.1, h5.2⟩
    rw [add_sub_cancel] at h6
    rw [h6, hl, h2.pos _ h5]

end IGBlueprint.Lib.N63_3Fin
