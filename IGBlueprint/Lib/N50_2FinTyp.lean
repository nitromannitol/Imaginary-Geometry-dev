import IGBlueprint.Lib.N50_2FinSit
import IGBlueprint.Lib.N48_2FinMsr

/-!
# Node 50.2: the target of a clean host and its field are independent

`tgt k z w W`: the coordinate of `w` in the disk of the walls `W`; it is a measurable function of the walls (`tgt_meas`). `spl_ae`: an almost sure
property of the walls and the field of the disk holds for almost every pair of the product. `typStep`: the step `TypStep`. `tgt_ae`: a measurable
property which holds for each fixed target and almost every field holds for the target and the field of each clean host.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw Fit J inR lawR rwa' dsa cel_of inR_null exists_list geo_ae disk_ex disk_data wal_ae wal_ae' walls_codd law_const plain_neg dd)

variable {K : ℝ} {z w : ℂ} {L R : PlaneField → Ray}

/-- The coordinate of `w` in the disk of the walls `W`. -/
def tgt (k : ℝ) (z w : ℂ) (W : Walls) : ℂ := Function.invFunOn (localCoord ((diskAt k W .right (w - z)).chartAt z)) H w

/-- The disk of the walls is good. -/
def Gdw (k : ℝ) (z w : ℂ) (W : Walls) : Prop := let l := diskAt k W .right (w - z)
  l.valid ∧ SupercriticalConformalCovariance.IsConformalBijection (localCoord (l.chartAt z)) H (points (l.window z)) ∧ w ∈ points (l.window z)

theorem gdw_ae (I : Inp) (hK : narrow K) (T : Two (dual K) z L R) (w : ℂ) : ∀ᵐ h ∂lawR (dual K) z w, Gdw (dual K) z w (wls (L h) (R h)) := by
  have hk := flw hK.1
  obtain ⟨q, L', R', i, S, T', rfl, rfl, rfl⟩ := exists_list hk T
  filter_upwards [ae_restrict_of_ae (geo_ae I.h343 I.h344 hk S T'), ae_restrict_mem₀ (inR_null hk T w)] with h G hin
  obtain ⟨hd, hw⟩ := disk_ex (i := i) (L := (L' · h)) (R := (R' · h)) G hin
  exact ⟨hd.1.1.1, (N34_5FinDsk.coord_conf (S := H) (V := points (_)) (disk_data (i := i) (L := (L' · h)) (R := (R' · h)) G hd.1).1.1).2, hw⟩

theorem std_R (k : ℝ) (z w : ℂ) : StdAe (lawR k z w) := by
  obtain ⟨S, i1, i2, c, d, a1, a2, a3⟩ := N32_3Fin.std_plaw k
  exact ⟨S, i1, i2, c, d, a1, a2, ae_restrict_of_ae a3⟩

theorem codd_R (I : Inp) (hK : narrow K) (T : Two (dual K) z L R) (w : ℂ) : ∀ᵐ h ∂lawR (dual K) z w, N36_2Fin.Codd (wls (L h) (R h)) := by
  have hk := flw hK.1
  obtain ⟨q, L', R', i, S, T', rfl, rfl, rfl⟩ := exists_list hk T
  exact ae_restrict_of_ae ((geo_ae I.h343 I.h344 hk S T').mono fun h G => walls_codd (L := (L' · h)) (R := (R' · h)) G i)

theorem fin_R (hK : narrow K) (z w : ℂ) : IsFiniteMeasure (lawR (dual K) z w) := by
  have hP := isProb_plaw (good (flw hK.1))
  unfold lawR; infer_instance

/-- **The target is a measurable function of the walls.** -/
theorem tgt_meas (I : Inp) (hK : narrow K) (T : Two (dual K) z L R) (w : ℂ) :
    AEMeasurable (tgt (dual K) z w) ((lawR (dual K) z w).map fun h => wls (L h) (R h)) ∧
      ∀ᵐ W ∂(lawR (dual K) z w).map fun h => wls (L h) (R h), tgt (dual K) z w W ∈ H := by
  have hk := flw hK.1
  have := fin_R hK z w
  obtain ⟨⟨h1, f, hf, h2⟩, -, -⟩ := N36_2Fin.cell_law I.h343 I.h344 hk T w
  have hs := std_R (dual K) z w
  have hc := codd_R I hK T w
  have g1 := wal_ae' hs h1 hc (p := Gdw (dual K) z w) (gdw_ae I hK T w)
  have g2 := wal_ae' hs h1 hc (p := fun W => f W = (diskAt (dual K) W .right (w - z)).chartCode) h2
  refine ⟨?_, ?_⟩
  · refine N48_2Fin.inv_meas (l := fun W : Walls => diskAt (dual K) W .right (w - z)) (hf.aemeasurable.congr g2) (g1.mono fun W h => h.1) z
      (g1.mono fun W h => h.2.1) aemeasurable_const (g1.mono fun W h => h.2.2)
  · filter_upwards [g1] with W h
    exact Function.invFunOn_mem (h.2.1.2.surjOn h.2.2)

theorem J_neg (hK : 4 < K) {Φ : HField → Prop} (h : ∀ᵐ g ∂(plainHeights (dual (dual K))).law, Φ (-g)) : ∀ᵐ g ∂J K, Φ g := by
  rw [dd hK, ← plain_neg K] at h
  filter_upwards [ae_of_ae_map N34_5FinDsk.meas_neg.aemeasurable h] with g hg
  rwa [neg_neg] at hg

theorem neg_J (hK : 4 < K) {Φ : HField → Prop} (h : ∀ᵐ g ∂J K, Φ g) : ∀ᵐ g ∂(plainHeights (dual (dual K))).law, Φ (-g) := by
  rw [dd hK]
  rw [← N36_2Fin.Fie.law_neg K] at h
  exact ae_of_ae_map N34_5FinDsk.meas_neg.aemeasurable h

/-- **An almost sure property of the walls and the field** holds for almost every pair. -/
theorem spl_ae (I : Inp) (hK : narrow K) (T : Two (dual K) z L R) (w : ℂ) {p : Walls → HField → Prop}
    (h : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ inR (dual K) z w → p (wls (L h) (R h)) (-(rwa' (dual K) z w L R h))) :
    ∀ᵐ h ∂plaw (sd (dual K)), h ∈ inR (dual K) z w → ∀ᵐ g ∂J K, p (wls (L h) (R h)) g := by
  have hk := flw hK.1
  have := fin_R hK z w
  have hC := cel_of I.h343 I.h344 hk T w
  have hnull := inR_null hk T w
  have hp := N34_5FinDsk.prob_plain (dual K)
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 : ∀ᵐ h ∂lawR (dual K) z w, p (wls (L h) (R h)) (-(rwa' (dual K) z w L R h)) := (ae_restrict_iff'₀ hnull).2 h
  have h2 := wal_ae (std_R (dual K) z w) hC.given.1 hC.given.2.1 (codd_R I hK T w) (p := fun a => p a.1 (-a.2)) h1
  rw [law_const hC.given] at h2
  have h3 := ae_of_ae_map hC.given.1 (Measure.ae_ae_of_ae_prod h2)
  refine (ae_restrict_iff'₀ hnull).1 (h3.mono fun h h4 => ?_)
  exact J_neg hK.1 h4

/-- **A measurable property** which holds for each fixed target. -/
theorem join_ae (I : Inp) (hK : narrow K) (T : Two (dual K) z L R) (w : ℂ) {E : Set (ℂ × HField)} (hE : MeasurableSet E)
    (h : ∀ v ∈ H, ∀ᵐ g ∂J K, (v, g) ∈ E) :
    ∀ᵐ h ∂plaw (sd (dual K)), h ∈ inR (dual K) z w → (tgt (dual K) z w (wls (L h) (R h)), -(rwa' (dual K) z w L R h)) ∈ E := by
  have hk := flw hK.1
  have := fin_R hK z w
  have hC := cel_of I.h343 I.h344 hk T w
  have hnull := inR_null hk T w
  have hp := N34_5FinDsk.prob_plain (dual K)
  obtain ⟨m1, m2⟩ := tgt_meas I hK T w
  obtain ⟨φ, hφ, e⟩ := m1
  have hF : Measurable fun a : Walls × HField => (φ a.1, -a.2) := (hφ.comp measurable_fst).prodMk (N34_5FinDsk.meas_neg.comp measurable_snd)
  have h2 : ∀ᵐ a ∂((lawR (dual K) z w).map fun h => wls (L h) (R h)).prod (plainHeights (dual (dual K))).law, (φ a.1, -a.2) ∈ E := by
    refine (Measure.ae_prod_iff_ae_ae (hF hE)).2 ?_
    filter_upwards [m2, e] with W h3 h4
    exact neg_J hK.1 (Φ := fun g => (φ W, g) ∈ E) (h _ (h4 ▸ h3))
  rw [← law_const hC.given] at h2
  have h5 := ae_of_ae_map (hC.given.1.prodMk hC.given.2.1) h2
  have h6 := ae_of_ae_map hC.given.1 e
  refine (ae_restrict_iff'₀ hnull).1 ?_
  filter_upwards [h5, h6] with h h7 h8
  rw [h8]; exact h7

/-! ### For hosts -/

/-- What is used of a host with two different labels. -/
structure Lk (K : ℝ) (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (h : PlaneField) (i j : ℕ) : Prop where
  iff : h ∈ inR (dual K) (z i) (z j) ↔ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)

theorem lk_ae (I : Inp) (hK : narrow K) {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hR : Rays K z L R) {i j : ℕ} (hij : z i ≠ z j) :
    ∀ᵐ h ∂plaw (sd (dual K)), Lk K z L R h i j := by
  have hk := flw hK.1
  obtain ⟨q, L', R', a, b, hq, hT, ha, hb, -, -, -, -⟩ := exists_pair hk hij (hR.two i) (hR.two j)
  filter_upwards [geo_ae I.h343 I.h344 hk hq hT] with h G
  have h1 := G.prj_act (u := z j) hq a
  rw [ha] at h1
  exact ⟨h1.symm⟩

theorem q_tgt {d : Host} (hc : d.clean) (S : Site d) : d.q = tgt d.k d.z d.u (d.b.walls d.i) := by
  have hv : d.C.valid := hc.2.1.1.1
  have e : ∀ y ∈ H, localCoord (d.C.chartAt d.z) y = d.C.project y + d.z := fun y hy => by
    show value (d.C.chartAt d.z (pt y)) = _
    rw [N34_5FinPrj.chartAt_pt hv _ hy]; rfl
  have h1 : localCoord (d.C.chartAt d.z) d.q = d.u := by
    show value (d.inC (pt d.q)) = _
    rw [S.q_eq]; rfl
  have hi : InjOn (localCoord (d.C.chartAt d.z)) H := fun x hx y hy e1 => by
    refine OnePoint.coe_injective (hc.2.2.2.1 (subset_closure ⟨x, hx, rfl⟩) (subset_closure ⟨y, hy, rfl⟩) ?_)
    show d.C.chartAt d.z (pt x) = d.C.chartAt d.z (pt y)
    rw [e x hx, e y hy] at e1
    rw [N34_5FinPrj.chartAt_pt hv _ hx, N34_5FinPrj.chartAt_pt hv _ hy, e1]
  have h2 : ∃ x ∈ H, localCoord (d.C.chartAt d.z) x = d.u := ⟨_, S.q_mem, h1⟩
  exact (hi (Function.invFunOn_mem h2) S.q_mem ((Function.invFunOn_eq h2).trans h1.symm)).symm

/-- **The step `TypStep`.** -/
theorem typStep : TypStep := by
  intro I K Φ hK H1 z L R hR
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)
    rw [hij]; exact lt_irrefl _
  have h0 := (H1 z L R hR)
  have h1 := spl_ae I hK (hR.two i) (z j) (p := fun W g => (diskAt (dual K) W .right (z j - z i)).cleanUpper (dual K) (z i) W →
      Φ (tgt (dual K) (z i) (z j) W) g) (by
    filter_upwards [h0, lk_ae I hK hR hij, siteStep I K z L R hK hR] with h h2 h3 h4 hin hu
    have hc : (hst K z L R h i j).clean := ⟨h3.iff.1 hin, hu⟩
    have h5 := h2 i j hc
    rw [q_tgt hc (h4 i j hc)] at h5
    exact h5)
  filter_upwards [h1, lk_ae I hK hR hij, siteStep I K z L R hK hR] with h h2 h3 h4 hc
  have h5 := h2 (h3.iff.2 hc.1)
  filter_upwards [h5] with g h6
  rw [q_tgt hc (h4 i j hc)]
  exact h6 hc.2

/-- **A measurable property which holds for each fixed target** holds for the target and the field of each clean host. -/
theorem tgt_ae (I : Inp) (hK : narrow K) {E : Set (ℂ × HField)} (hE : MeasurableSet E) (h : ∀ v ∈ H, ∀ᵐ g ∂J K, (v, g) ∈ E)
    {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hR : Rays K z L R) : Cln K z L R fun d => (d.q, d.g) ∈ E := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)
    rw [hij]; exact lt_irrefl _
  filter_upwards [join_ae I hK (hR.two i) (z j) hE h, lk_ae I hK hR hij, siteStep I K z L R hK hR] with h h2 h3 h4 hc
  have h5 := h2 (h3.iff.2 hc.1)
  rw [q_tgt hc (h4 i j hc)]
  exact h5

end IGBlueprint.Lib.N50_2Fin
