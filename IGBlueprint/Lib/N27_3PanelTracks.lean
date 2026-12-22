import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N27_3TipFiber
import IGBlueprint.Lib.N27_3Track
import IGBlueprint.Lib.N27_3HalfTrack
import IGBlueprint.Lib.N27_3Pole

/-!
The key of one sample and the two arm tracks in the half plane.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
open InteractingSLE.Foundations.ThetaCurve

/-- The extension of the disk chart takes a tip value only at the point of the circle that the
report sends to that tip. -/
theorem tipReport_unique {U : Window} {z : Fin 2 → ℂ} {c : CutCode} {V : Window} {a : ℂ}
    {ρ : ℝ} (hV : ConformalDisk V) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points V)
    (S : DiskSheet (U := U) z c V a ρ) {r : Store U} (hr : r ∈ TipReports z c V a)
    (i : Fin 2) {y : ℂ} (hy : y ∈ closedBall (0 : ℂ) 1)
    (h : extendFrom D (S.F r) y = tip z c i r) : y = S.x i r := by
  obtain ⟨hcont, heq, hfr, himg, hne, hx⟩ := S.ends r hr
  obtain ⟨hg, ht⟩ := hr
  have hdom : reportDomain z c V a ρ r =
      connectedComponentIn (points V \ (past z c 0 r ∪ past z c 1 r)) a := if_pos hg
  obtain ⟨hg0, hg1, ha0, ha1⟩ := hg
  have hgi : ∀ i : Fin 2, GoodRun z c V i r := by
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have harm : ∀ i, Arm V (past z c i r) := fun i => goodRun_arm z c hV.1 (hgi i)
  have hloc : ∀ i, Lib.SphereRiemann.LocConn (past z c i r) := by
    intro i
    obtain ⟨hη, -, ⟨N, hN⟩, ht', -⟩ := hgi i
    rw [past_eq_image z c hη hN ht']
    have hf : Continuous (fun t => ((reported i r).2.2.2 (c i).2).η t + z (reported i r).1) :=
      hη.add continuous_const
    have hl : Tendsto (fun t => ((reported i r).2.2.2 (c i).2).η t + z (reported i r).1)
        atBot (𝓝 (z (reported i r).1)) := by
      simpa only [zero_add] using
        (tendsto_eta_atBot hη ht').add_const (z (reported i r).1)
    exact locConn_insert_Iic hf hl N
  have htip : ∀ i, tip z c i r ∈ past z c i r := by
    intro i
    obtain ⟨-, -, ⟨N, hN⟩, -⟩ := hgi i
    rw [tip_eq z c hN]
    exact subset_closure ⟨(N : ℚ), by simp⟩
  have haV : a ∈ points V := ha (mem_ball_self hρ)
  have haP : a ∈ points V \ (past z c 0 r ∪ past z c 1 r) := ⟨haV, fun h => h.elim ha0 ha1⟩
  have hFd := (S.chart r).1
  have hFb := (S.chart r).2
  rw [hdom] at hFb
  have huniq : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      extendFrom D (S.F r) x = tip z c i r → extendFrom D (S.F r) y = tip z c i r → x = y := by
    have h := ht i
    fin_cases i
    · exact tip_unique hV (harm 0) (harm 1) (hloc 0) (hloc 1) haP hFd hFb (htip 0)
        h.1 h.2.1 h.2.2.1
    · have he : past z c 0 r ∪ past z c 1 r = past z c 1 r ∪ past z c 0 r := union_comm _ _
      rw [he] at haP hFb
      exact tip_unique hV (harm 1) (harm 0) (hloc 1) (hloc 0) haP hFd hFb (htip 1)
        h.1 h.2.1 h.2.2.1
  exact huniq y hy (S.x i r) (sphere_subset_closedBall (hx i).1) h (hx i).2

/-- Two arcs of the disk that start on the circle and meet once form a crosscut. -/
theorem exists_join_arc {P Q : ℝ → ℂ} {u s v t : ℝ} {x y : ℂ} (hus : u < s) (hvt : v < t)
    (hP : ContinuousOn P (Icc u s)) (hQ : ContinuousOn Q (Icc v t))
    (hPi : InjOn P (Icc u s)) (hQi : InjOn Q (Icc v t))
    (hPu : P u = x) (hQv : Q v = y) (hmeet : P s = Q t)
    (hsep : ∀ a ∈ Icc u s, ∀ b ∈ Ico v t, P a ≠ Q b)
    (hPD : MapsTo P (Ioc u s) (ball 0 1)) (hQD : MapsTo Q (Ioc v t) (ball 0 1)) :
    ∃ w : ℝ → ℂ, IsArcFrom w x y ∧ arcInt w ⊆ ball 0 1 ∧ arc w ⊆ P '' Icc u s ∪ Q '' Icc v t ∧
      P '' Icc u s ⊆ arc w ∧ Q '' Icc v t ⊆ arc w := by
  set f : ℝ → ℝ := fun τ => u + 2 * τ * (s - u) with hf
  set g : ℝ → ℝ := fun τ => t - (2 * τ - 1) * (t - v) with hg
  set w : ℝ → ℂ := fun τ => if τ ≤ 1 / 2 then P (f τ) else Q (g τ) with hw
  have hsu : 0 < s - u := sub_pos.2 hus
  have htv : 0 < t - v := sub_pos.2 hvt
  have hfm : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), f τ ∈ Icc u s := by
    intro τ hτ
    have h1 : 0 ≤ 2 * τ * (s - u) := mul_nonneg (by linarith [hτ.1]) hsu.le
    have h2 : 2 * τ * (s - u) ≤ 1 * (s - u) :=
      mul_le_mul_of_nonneg_right (by linarith [hτ.2]) hsu.le
    exact ⟨by simp only [hf]; linarith, by simp only [hf]; linarith⟩
  have hgm : ∀ τ ∈ Icc (1 / 2 : ℝ) 1, g τ ∈ Icc v t := by
    intro τ hτ
    have h1 : 0 ≤ (2 * τ - 1) * (t - v) := mul_nonneg (by linarith [hτ.1]) htv.le
    have h2 : (2 * τ - 1) * (t - v) ≤ 1 * (t - v) :=
      mul_le_mul_of_nonneg_right (by linarith [hτ.2]) htv.le
    exact ⟨by simp only [hg]; linarith, by simp only [hg]; linarith⟩
  have hw1 : ∀ τ, τ ≤ 1 / 2 → w τ = P (f τ) := fun τ h => if_pos h
  have hw2 : ∀ τ, 1 / 2 ≤ τ → w τ = Q (g τ) := by
    intro τ h
    rcases h.eq_or_lt with h | h
    · subst h
      have e1 : f (1 / 2) = s := by simp only [hf]; ring
      have e2 : g (1 / 2) = t := by simp only [hg]; ring
      rw [hw1 _ le_rfl, e1, e2, hmeet]
    · exact if_neg (not_le.2 h)
  have hwc : ContinuousOn w (Icc 0 1) := by
    have h1 : ContinuousOn w (Icc 0 (1 / 2)) := by
      refine (hP.comp (s := Icc 0 (1 / 2)) (f := f) (Continuous.continuousOn (by fun_prop))
        hfm).congr fun τ hτ => hw1 τ hτ.2
    have h2 : ContinuousOn w (Icc (1 / 2) 1) := by
      refine (hQ.comp (s := Icc (1 / 2) 1) (f := g) (Continuous.continuousOn (by fun_prop))
        hgm).congr fun τ hτ => hw2 τ hτ.1
    have h := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
  have hcross : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), ∀ σ ∈ Ioc (1 / 2 : ℝ) 1, w τ ≠ w σ := by
    intro τ hτ σ hσ h
    rw [hw1 τ hτ.2, hw2 σ hσ.1.le] at h
    refine hsep (f τ) (hfm τ hτ) (g σ) ⟨(hgm σ ⟨hσ.1.le, hσ.2⟩).1, ?_⟩ h
    have : 0 < (2 * σ - 1) * (t - v) := mul_pos (by linarith [hσ.1]) htv
    simp only [hg]
    linarith
  have hwi : InjOn w (Icc 0 1) := by
    intro τ hτ σ hσ h
    rcases le_or_gt τ (1 / 2) with h1 | h1 <;> rcases le_or_gt σ (1 / 2) with h2 | h2
    · rw [hw1 τ h1, hw1 σ h2] at h
      have he := hPi (hfm τ ⟨hτ.1, h1⟩) (hfm σ ⟨hσ.1, h2⟩) h
      simp only [hf] at he
      have := mul_right_cancel₀ hsu.ne' (add_left_cancel he)
      linarith
    · exact (hcross τ ⟨hτ.1, h1⟩ σ ⟨h2, hσ.2⟩ h).elim
    · exact (hcross σ ⟨hσ.1, h2⟩ τ ⟨h1, hτ.2⟩ h.symm).elim
    · rw [hw2 τ h1.le, hw2 σ h2.le] at h
      have he := hQi (hgm τ ⟨h1.le, hτ.2⟩) (hgm σ ⟨h2.le, hσ.2⟩) h
      simp only [hg] at he
      have := mul_right_cancel₀ htv.ne' (sub_right_inj.1 he)
      linarith
  have hw0 : w 0 = x := by
    rw [hw1 0 (by norm_num)]
    simp only [hf, mul_zero, zero_mul, add_zero, hPu]
  have hwe : w 1 = y := by
    rw [hw2 1 (by norm_num)]
    have : g 1 = v := by simp only [hg]; ring
    rw [this, hQv]
  refine ⟨w, ⟨hwc, hwi, hw0, hwe⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    rcases le_or_gt τ (1 / 2) with h1 | h1
    · rw [hw1 τ h1]
      refine hPD ⟨?_, (hfm τ ⟨hτ.1.le, h1⟩).2⟩
      have : 0 < 2 * τ * (s - u) := mul_pos (by linarith [hτ.1]) hsu
      simp only [hf]
      linarith
    · rw [hw2 τ h1.le]
      refine hQD ⟨?_, (hgm τ ⟨h1.le, hτ.2.le⟩).2⟩
      have : (2 * τ - 1) * (t - v) < 1 * (t - v) :=
        mul_lt_mul_of_pos_right (by linarith [hτ.2]) htv
      simp only [hg]
      linarith
  · rintro _ ⟨τ, hτ, rfl⟩
    rcases le_or_gt τ (1 / 2) with h1 | h1
    · rw [hw1 τ h1]
      exact Or.inl (mem_image_of_mem _ (hfm τ ⟨hτ.1, h1⟩))
    · rw [hw2 τ h1.le]
      exact Or.inr (mem_image_of_mem _ (hgm τ ⟨h1.le, hτ.2⟩))
  · rintro _ ⟨a, ha, rfl⟩
    set τ := (a - u) / (2 * (s - u)) with hτ
    have h0 : 0 ≤ τ := div_nonneg (by linarith [ha.1]) (by linarith)
    have h1 : τ ≤ 1 / 2 := by
      rw [hτ, div_le_iff₀ (by linarith)]
      linarith [ha.2]
    refine ⟨τ, ⟨h0, by linarith⟩, ?_⟩
    have : f τ = a := by
      simp only [hf, hτ]
      field_simp
      ring
    rw [hw1 τ h1, this]
  · rintro _ ⟨b, hb, rfl⟩
    set τ := (1 + (t - b) / (t - v)) / 2 with hτ
    have h3 : 0 ≤ (t - b) / (t - v) := div_nonneg (by linarith [hb.2]) htv.le
    have h4 : (t - b) / (t - v) ≤ 1 := by
      rw [div_le_one htv]
      linarith [hb.1]
    have h1 : 1 / 2 ≤ τ := by rw [hτ]; linarith
    have h2 : τ ≤ 1 := by rw [hτ]; linarith
    refine ⟨τ, ⟨by linarith, h2⟩, ?_⟩
    have : g τ = b := by
      simp only [hg, hτ]
      field_simp
      ring
    rw [hw2 τ h1, this]

theorem jointTracks {k : ℝ} (d : Background) (z : Fin 2 → ℂ) (y : Fin 2 → Ray)
    (hreg : ∀ i, Transfer.regular d.U (z i) (y i)) (θ : Fin 2 → ℝ)
    (V : Window) (hV : V ≤ d.U) (L : Set Window) (hl : DiskList V L)
    {l r m n T s t d' : ℝ}
    (hp : ClearPair V (Passage.ray d.U (z 0) (y 0) k (θ 0))
      (Passage.ray d.U (z 1) (y 1) k (θ 1)) l r m n)
    (hs : s ∈ Ioo l T) (hT : T < r) (ht : t ∈ Ioo m n)
    (hfirst : (Passage.ray d.U (z 0) (y 0) k (θ 0)).firstAt
      (Passage.ray d.U (z 1) (y 1) k (θ 1)) T s t)
    (hd : d' ∈ Ioo l s) :
    ∃ (U' : L) (c : CutCode) (q e : ℕ), ((c 0).1 : ℝ) ∈ Ioo l d' ∧ ((c 1).1 : ℝ) ∈ Ioo m t ∧
      (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (y i) (c i).2) ∧
      ball (TopologicalSpace.denseSeq ℂ q) (1 / ((e : ℝ) + 1)) ⊆ points U'.1 ∧
      ∀ (S : DiskSheet (U := d.U) z c U'.1 (TopologicalSpace.denseSeq ℂ q) (1 / ((e : ℝ) + 1)))
        (M : Fld d.U), ∃ (p₀ : ℚ) (sw : Bool), ∀ K : HalfSheet S sw (cis p₀),
          cutReport d.U z c y M ∈ TipReports z c U'.1 (TopologicalSpace.denseSeq ℂ q) ∧
          S.Ordered sw (cis p₀) (cutReport d.U z c y M) ∧
          ∃ p : Fin 2 → ℝ → ℂ,
            (∀ i, PreTrack H (fun w => K.m (cutReport d.U z c y M, w)) (spot sw i)
              (Passage.ray d.U (z i) (y i) k (θ i)) ((c i).1 : ℝ) (![r, n] i) (p i)) ∧
            ExteriorStart (p 0) (p 1) ((c 0).1 : ℝ) ((c 1).1 : ℝ) T s t := by
  set a0 := Passage.ray d.U (z 0) (y 0) k (θ 0) with ha0
  set a1 := Passage.ray d.U (z 1) (y 1) k (θ 1) with ha1
  have hpa := hp.1
  have hpb := hp.2.1
  have hsr : s < r := hs.2.trans hT
  have hmeet : a0.pos s = a1.pos t := hfirst.2.2.2.2.1
  have hsI : s ∈ Icc l r := ⟨hs.1.le, hsr.le⟩
  have htI : t ∈ Icc m n := ⟨ht.1.le, ht.2.le⟩
  -- a window of the list that carries both arms
  set K := a0.pos '' Icc l r ∪ a1.pos '' Icc m n with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn (freshInterval_continuousOn hpa.1)).union
      (isCompact_Icc.image_of_continuousOn (freshInterval_continuousOn hpb.1))
  have hKn : IsConnected K := by
    refine IsConnected.union ⟨a0.pos s, mem_image_of_mem _ hsI, hmeet ▸ mem_image_of_mem _ htI⟩
      ((isConnected_Icc (hsI.1.trans hsI.2)).image _ (freshInterval_continuousOn hpa.1))
      ((isConnected_Icc (htI.1.trans htI.2)).image _ (freshInterval_continuousOn hpb.1))
  have hKV : K ⊆ points V := union_subset (hpa.2.1.image_subset) (hpb.2.1.image_subset)
  obtain ⟨U', hU'L, hKU⟩ := hl.2.2 K hKc hKn hKV
  obtain ⟨hU'cpt, hU'cl, f₀, hf₀⟩ := hl.2.1 U' hU'L
  have hU'V : points U' ⊆ points V := subset_closure.trans hU'cl
  have hU' : ConformalDisk U' := ⟨hU'cpt, f₀, hf₀⟩
  have harm' : ∀ (a : Passage) (l r : ℝ), ClearArm V a l r → a.pos '' Icc l r ⊆ points U' →
      ClearArm U' a l r := by
    intro a l r h hsub
    obtain ⟨u, hu, hul, hout⟩ := h.2.2
    exact ⟨h.1, mapsTo_iff_image_subset.2 hsub, u, hu, hul, fun h => hout (hU'V h)⟩
  have hp' : ClearPair U' a0 a1 l r m n :=
    ⟨harm' _ _ _ hpa (subset_union_left.trans hKU), harm' _ _ _ hpb
      (subset_union_right.trans hKU), hp.2.2.1, hp.2.2.2⟩
  obtain ⟨c, q, e, hu, hv, hcn, hball, hab, hba, hsC, hTip⟩ :=
    exists_cuts_tipReports (U := d.U) (V := U') (z := z) (y := y) hreg (k := k) (θ := θ)
      hp' hs hT ht hmeet hd
  refine ⟨⟨U', hU'L⟩, c, q, e, hu, hv, hcn, hball, ?_⟩
  obtain ⟨anc, hanc⟩ : ∃ anc, anc = TopologicalSpace.denseSeq ℂ q := ⟨_, rfl⟩
  obtain ⟨ρ, hρe⟩ : ∃ ρ : ℝ, ρ = 1 / ((e : ℝ) + 1) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρe]; positivity
  rw [← hanc, ← hρe]
  rw [← hanc, ← hρe] at hball
  rw [← hanc] at hTip
  intro S M
  set R := cutReport d.U z c y M with hRdef
  have hR : R ∈ TipReports z c U' anc := hTip M
  set u : ℝ := ((c 0).1 : ℝ) with hue
  set v : ℝ := ((c 1).1 : ℝ) with hve
  have hus : u < s := hu.2.trans hd.2
  have hvt : v < t := hv.2
  have huT : u < T := hus.trans hs.2
  have hur : u < r := hus.trans hsr
  have hvn : v < n := hvt.trans ht.2
  -- the report domain and the tips
  have hpast : ∀ i, past z c i R =
      (Passage.ray d.U (z i) (y i) k (θ i)).earlier ((c i).1 : ℝ) :=
    fun i => past_cutReport hreg hcn i k (θ i)
  have htip : ∀ i, tip z c i R =
      (Passage.ray d.U (z i) (y i) k (θ i)).pos ((c i).1 : ℝ) :=
    fun i => tip_cutReport hreg hcn i k (θ i)
  have hdom : reportDomain z c U' anc ρ R =
      connectedComponentIn (points U' \ (a0.earlier u ∪ a1.earlier v)) anc := by
    have h : reportDomain z c U' anc ρ R =
        connectedComponentIn (points U' \ (past z c 0 R ∪ past z c 1 R)) anc := if_pos hR.1
    rw [h, hpast, hpast]
  set Ω' := reportDomain z c U' anc ρ R with hΩ
  have hΩo : IsOpen Ω' := (reportDomain_properties z c hU' hρ hball R).1
  obtain ⟨hGc, hGeq, hGfr, hGimg, hxne, hx⟩ := S.ends R hR
  set G := extendFrom D (S.F R) with hG
  have hFb : BijOn (S.F R) (ball 0 1) Ω' := (S.chart R).2
  -- both arms after the cuts lie in the report domain
  have hau : Icc u r ⊆ Icc l r := Icc_subset_Icc hu.1.le le_rfl
  have hbv : Icc v n ⊆ Icc m n := Icc_subset_Icc hv.1.le le_rfl
  obtain ⟨hScon, hSsub⟩ := cut_pieces_connected (U := U') hp'.1 hp'.2.1
    (show u ∈ Ioo l s from ⟨hu.1, hus⟩) hsr (show v ∈ Ioo m t from hv) ht.2 hmeet hab hba
    ((image_mono hau).trans hp'.1.2.1.image_subset)
    ((image_mono hbv).trans hp'.2.1.2.1.image_subset)
  have hsS : a0.pos s ∈ a0.pos '' Ioc u r ∪ a1.pos '' Ioc v n :=
    Or.inl (mem_image_of_mem _ ⟨hus, hsr.le⟩)
  have hSΩ : a0.pos '' Ioc u r ∪ a1.pos '' Ioc v n ⊆ Ω' := by
    have hsC' : a0.pos s ∈ connectedComponentIn (points U' \ (a0.earlier u ∪ a1.earlier v)) anc := by
      rw [hanc]
      exact hsC
    rw [hdom, connectedComponentIn_eq hsC']
    exact hScon.isPreconnected.subset_connectedComponentIn hsS hSsub
  have htrack : ∀ (i : Fin 2) (a : Passage) (u' r' : ℝ), u' < r' → ContinuousOn a.pos (Icc u' r') →
      InjOn a.pos (Icc u' r') → MapsTo a.pos (Ioc u' r') Ω' → a.pos u' ∉ Ω' →
      tip z c i R = a.pos u' →
      ∃ P : ℝ → ℂ, ContinuousOn P (Icc u' r') ∧ InjOn P (Icc u' r') ∧ P u' = S.x i R ∧
        MapsTo P (Ioc u' r') (ball 0 1) ∧ ∀ τ ∈ Icc u' r', G (P τ) = a.pos τ := by
    intro i a u' r' _ hc hi hm hout htp
    exact exists_disk_track hΩo hFb hGc hGeq hGfr hc hi hm hout (hx i).1
      ((hx i).2.trans htp)
      (fun w hw h => tipReport_unique hU' hρ hball S hR i hw (h.trans htp.symm))
  have hout : ∀ (a : Passage) (u' : ℝ), a.pos u' ∈ a.earlier u' →
      a.earlier u' ⊆ a0.earlier u ∪ a1.earlier v → a.pos u' ∉ Ω' := by
    intro a u' h1 h2 h
    rw [hdom] at h
    exact (connectedComponentIn_subset _ _ h).2 (h2 h1)
  obtain ⟨P0, hP0c, hP0i, hP0u, hP0D, hP0G⟩ := htrack 0 a0 u r hur
    ((freshInterval_continuousOn hpa.1).mono hau) ((freshInterval_injOn hpa.1).mono hau)
    (fun τ hτ => hSΩ (Or.inl (mem_image_of_mem _ hτ)))
    (hout a0 u (subset_closure (mem_image_of_mem _
      ⟨time_mem hreg hcn 0 k (θ 0) le_rfl, self_mem_Iic⟩)) subset_union_left) (htip 0)
  obtain ⟨P1, hP1c, hP1i, hP1u, hP1D, hP1G⟩ := htrack 1 a1 v n hvn
    ((freshInterval_continuousOn hpb.1).mono hbv) ((freshInterval_injOn hpb.1).mono hbv)
    (fun τ hτ => hSΩ (Or.inr (mem_image_of_mem _ hτ)))
    (hout a1 v (subset_closure (mem_image_of_mem _
      ⟨time_mem hreg hcn 1 k (θ 1) le_rfl, self_mem_Iic⟩)) subset_union_right) (htip 1)
  -- the crosscut up to the first meeting
  have hsur : s ∈ Icc u r := ⟨hus.le, hsr.le⟩
  have htvn : t ∈ Icc v n := ⟨hvt.le, ht.2.le⟩
  have hsub0 : Icc u s ⊆ Icc u r := Icc_subset_Icc le_rfl hsr.le
  have hsub1 : Icc v t ⊆ Icc v n := Icc_subset_Icc le_rfl ht.2.le
  have hPQ : P0 s = P1 t := by
    have h0 : P0 s ∈ ball (0 : ℂ) 1 := hP0D ⟨hus, hsr.le⟩
    have h1 : P1 t ∈ ball (0 : ℂ) 1 := hP1D ⟨hvt, ht.2.le⟩
    refine hFb.injOn h0 h1 ?_
    rw [← hGeq h0, ← hGeq h1, hP0G s hsur, hP1G t htvn, hmeet]
  have hI0 : ∀ τ, τ ∈ Icc l r → τ ∈ a0.I := fun τ hτ => hpa.1.2.1 hτ
  have hI1 : ∀ τ, τ ∈ Icc m n → τ ∈ a1.I := fun τ hτ => hpb.1.2.1 hτ
  have hdisj : ∀ α ∈ Icc u r, α ≤ T → ∀ β ∈ Icc v n, β < t → a0.pos α ≠ a1.pos β := by
    intro α hα hαT β hβ hβt h
    exact disjoint_left.1 hfirst.2.2.2.2.2 (mem_image_of_mem _ ⟨hI1 β (hbv hβ), hβt⟩)
      (h ▸ mem_image_of_mem _ ⟨hI0 α (hau hα), hαT⟩)
  have hsep : ∀ α ∈ Icc u s, ∀ β ∈ Ico v t, P0 α ≠ P1 β := by
    intro α hα β hβ h
    have hβn : β ∈ Icc v n := ⟨hβ.1, hβ.2.le.trans ht.2.le⟩
    refine hdisj α (hsub0 hα) (hα.2.trans hs.2.le) β hβn hβ.2 ?_
    rw [← hP0G α (hsub0 hα), ← hP1G β hβn, h]
  obtain ⟨w, hw, hwi, hwsub, hw0, hw1⟩ := exists_join_arc (x := S.x 0 R) (y := S.x 1 R) hus hvt
    (hP0c.mono hsub0) (hP1c.mono hsub1) (hP0i.mono hsub0) (hP1i.mono hsub1) hP0u hP1u hPQ hsep
    (fun τ hτ => hP0D ⟨hτ.1, hτ.2.trans hsr.le⟩) (fun τ hτ => hP1D ⟨hτ.1, hτ.2.trans ht.2.le⟩)
  have hTur : T ∈ Icc u r := ⟨huT.le, hT.le⟩
  set zT := P0 T with hzT
  have hzTD : zT ∈ ball (0 : ℂ) 1 := hP0D ⟨huT, hT.le⟩
  have hzTw : zT ∉ arc w := by
    intro h
    rcases hwsub h with ⟨α, hα, he⟩ | ⟨β, hβ, he⟩
    · have := hP0i (hsub0 hα) hTur he
      linarith [hα.2, hs.2]
    · have hβn := hsub1 hβ
      have he' : a0.pos T = a1.pos β := by
        rw [← hP0G T hTur, ← hP1G β hβn, he]
      rcases hβ.2.eq_or_lt with h | h
      · rw [h, ← hPQ] at he
        have := hP0i hsur hTur he
        linarith [hs.2]
      · exact hdisj T hTur le_rfl β hβn h he'
  obtain ⟨p₀, hp0, hp1, hpcl⟩ := exists_rat_pole (a := S.x 0 R) (b := S.x 1 R) (hx 0).1 (hx 1).1
    hxne hw hwi (z := zT) ⟨hzTD, hzTw⟩
  set pole := cis p₀ with hpole
  have hpn : ‖pole‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp0' : pole ≠ 0 := norm_ne_zero_iff.1 (by rw [hpn]; exact one_ne_zero)
  have hxn : ∀ i, ‖S.x i R‖ = 1 := fun i => mem_sphere_zero_iff_norm.1 (hx i).1
  have hxp : ∀ i, S.x i R ≠ pole := by
    intro i h
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h' | h' <;> subst h'
    · exact hp0 h.symm
    · exact hp1 h.symm
  have hcot : circleCot (S.x 0 R / pole) ≠ circleCot (S.x 1 R / pole) := by
    intro h
    have hq : ∀ i, ‖S.x i R / pole‖ = 1 := fun i => by rw [norm_div, hxn, hpn, div_one]
    have h1 : ∀ i, S.x i R / pole ≠ 1 := fun i h => hxp i (by
      rw [div_eq_one_iff_eq hp0'] at h
      exact h)
    have := circleCot_injOn (hq 0) (h1 0) (hq 1) (h1 1) h
    exact hxne ((div_left_inj' hp0').1 this)
  obtain ⟨sw, hord⟩ : ∃ sw : Bool, S.Ordered sw pole R := by
    rcases lt_or_gt_of_ne hcot with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  refine ⟨p₀, sw, fun K => ⟨hR, hord, ?_⟩⟩
  set τ := S.tau sw pole R with hτ
  have hτp : 0 < τ.im := startTau_im_pos _ _ _
  have hspot : ∀ i, startMob pole τ (spot sw i) = S.x i R := by
    intro i
    have hv' := startMob_values (hxn (bif sw then 1 else 0)) (hxn (bif sw then 0 else 1)) hpn
      (hxp _) (hxp _) hord
    have h01 : i = 0 ∨ i = 1 := Fin.exists_fin_two.1 ⟨i, rfl⟩
    rcases h01 with h | h <;> subst h <;> cases sw
    · simpa [spot, hτ, DiskSheet.tau] using hv'.1
    · simpa [spot, hτ, DiskSheet.tau] using hv'.2
    · simpa [spot, hτ, DiskSheet.tau] using hv'.2
    · simpa [spot, hτ, DiskSheet.tau] using hv'.1
  have hhalf : ∀ (i : Fin 2) (a : Passage) (u' r' : ℝ) (P : ℝ → ℂ), u' < r' →
      Icc u' r' ⊆ a.I → ContinuousOn P (Icc u' r') → InjOn P (Icc u' r') → P u' = S.x i R →
      MapsTo P (Ioc u' r') (ball 0 1) → (∀ t ∈ Icc u' r', G (P t) = a.pos t) →
      ∃ p : ℝ → ℂ, PreTrack H (fun w => K.m (R, w)) (spot sw i) a u' r' p ∧
        ∀ t ∈ Icc u' r', p t ∈ H ∪ {(spot sw i : ℂ)} ∧ startMob pole τ (p t) = P t := by
    intro i a u' r' P hur' hI hPc hPi hPu hPD hPG
    obtain ⟨p, hpc, hpi, hpu, hpH, hpm, L', hL, harg⟩ := exists_half_track (s := spot sw i)
      (x := S.x i R) hur' hpn hτp (hxn i) (hxp i) (hspot i) hPc hPi hPu hPD
    refine ⟨p, ⟨hur', hpc, hpi, hpu, hI, hpH, fun t ht => ?_, L', hL, harg⟩, fun t ht => ?_⟩
    · have htc := Ioc_subset_Icc_self ht
      show K.m (R, p t) = a.pos t
      rw [K.eq, ← hτ, hpm t htc, ← hGeq (hPD ht), hPG t htc]
    · refine ⟨?_, hpm t ht⟩
      rcases ht.1.eq_or_lt with h | h
      · exact Or.inr (by rw [← h]; exact hpu)
      · exact Or.inl (hpH ⟨h, ht.2⟩)
  obtain ⟨p0, hpt0, hpm0⟩ := hhalf 0 a0 u r P0 hur (hau.trans hpa.1.2.1) hP0c hP0i hP0u hP0D hP0G
  obtain ⟨p1, hpt1, hpm1⟩ := hhalf 1 a1 v n P1 hvn (hbv.trans hpb.1.2.1) hP1c hP1i hP1u hP1D hP1G
  refine ⟨![p0, p1], fun i => ?_, ?_⟩
  · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h | h <;> subst h
    · exact hpt0
    · exact hpt1
  show ¬Bornology.IsBounded (connectedComponentIn (H \ (p0 '' Icc u s ∪ p1 '' Icc v t)) (p0 T))
  have hpTH : p0 T ∈ H := hpt0.2.2.2.2.2.1 ⟨huT, hT.le⟩
  have hinv : startInv pole τ zT = p0 T := by
    have hzne : zT ≠ pole := by
      intro h
      have := mem_ball_zero_iff.1 hzTD
      rw [h, hpn] at this
      exact lt_irrefl _ this
    have h1 : startMob pole τ (startInv pole τ zT) = zT := startMob_startInv hp0' hτp hzne
    have h2 : 0 < (startInv pole τ zT).im := by
      rw [startInv_im hpn hzne]
      refine div_pos (mul_pos hτp ?_) (Complex.normSq_pos.2 (sub_ne_zero.2 hzne))
      have := mem_ball_zero_iff.1 hzTD
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg zT]
    exact (bijOn_startMob hpn hτp).injOn h2 hpTH (h1.trans (hpm0 T hTur).2.symm)
  rw [← hinv]
  refine not_isBounded_of_pole hpn hτp (A := arc w) ⟨hzTD, hzTw⟩ hpcl ?_
  rintro w' (⟨α, hα, rfl⟩ | ⟨β, hβ, rfl⟩) -
  · rw [(hpm0 α (hsub0 hα)).2]
    exact hw0 (mem_image_of_mem _ hα)
  · rw [(hpm1 β (hsub1 hβ)).2]
    exact hw1 (mem_image_of_mem _ hβ)

end IGBlueprint.Lib.N27_3
