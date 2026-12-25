import IGBlueprint.Lib.PrintedP4DiskStay
import IGBlueprint.Lib.PrintedP4PathSame

/-!
# Two helper rays of one angle in a proper window leave every common stretch together

The flow lines of one angle from two points of a proper window, equal or not, read from one field:
up to any two of their times, a stretch which they share goes on until one of the two traces reaches
the end of a window. The plane pieces are stopped traces of the lines.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N29_11Fin

open private pc pc_congr Run run_of_passages stop_facts_with cont_pos
  from IGBlueprint.Lib.PrintedP11Window

/-- Every stretch which `A` and `B` share before the times `T` and `T'` goes on until one of the two
times. -/
def Stretched (A B : Passage) (T T' : ℝ) : Prop :=
  ∀ s₀ t₀ u₀ v₀ : ℝ, s₀ < u₀ → u₀ ≤ T → t₀ < v₀ → v₀ ≤ T' → A.piece s₀ u₀ = B.piece t₀ v₀ →
    ∃ u v, u ≤ T ∧ v ≤ T' ∧ s₀ < u ∧ t₀ < v ∧ A.piece s₀ u = B.piece t₀ v ∧ A.pos u = B.pos v ∧
      (u = T ∨ v = T')

variable {Ω : Type} [MeasurableSpace Ω]

theorem helper_pairs (b : Background) (hb : b.U ≠ ⊤) (k : ℝ) (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray)
    (hg : SameField b k P z (fun _ => θ) h γ) :
    ∀ᵐ x ∂P, ∀ r ∈ (Passage.ray b.U (z 0) (γ x 0) k θ).I,
      ∀ r' ∈ (Passage.ray b.U (z 1) (γ x 1) k θ).I,
      ∃ (A B : Passage) (T T' : ℝ), r < T ∧ r' < T' ∧ ArcsTo A T ∧ ArcsTo B T' ∧
        EqOn A.pos (Passage.ray b.U (z 0) (γ x 0) k θ).pos (Iic T) ∧
        EqOn B.pos (Passage.ray b.U (z 1) (γ x 1) k θ).pos (Iic T') ∧ Stretched A B T T' := by
  obtain ⟨hk, hfit, hP, hh, hs⟩ := hg
  rcases IGBlueprint.Lib.N25_1Fin.bg_cases hfit with ⟨hUt, U, m, rfl, hG, hm, hc⟩ | ⟨-, rfl⟩
  swap
  · exact absurd rfl hb
  have hh' : HasLawOn P h (gffLaw U m) := by
    have h1 : (Background.proper U m).law = gffLaw U m := ite_eq_right hUt
    rwa [h1] at hh
  obtain ⟨hPG, ⟨F, hF⟩, -⟩ := graph28_3 @IGBlueprint.n27_5 @IGBlueprint.n28_2 hk
  have hr := IGBlueprint.Lib.N21_2.seed_r_pos (good hk)
  -- the plane: whole lines stay together, hence stopped traces run together
  choose S _ hS hSe using fun i : Fin 2 => exists_ray_sample hk hF θ (z i)
  have htame : ∀ i, ∀ᵐ g ∂plaw (sd k), Tame (Passage.ray ⊤ (z i) (S i g) k θ) := fun i =>
    IGBlueprint.Lib.N29_11.ae_tame (b := .plane (sd k).r) hk (fits_plane hk) rfl
      (isProb_plaw (good hk)) ⟨aemeasurable_id, Measure.map_id⟩ (hS i)
  have hpl : ∀ᵐ g ∂plaw (sd k),
      StayTogether (Passage.ray ⊤ (z 0) (S 0 g) k θ) (Passage.ray ⊤ (z 1) (S 1 g) k θ) := by
    by_cases hww : z 0 = z 1
    · filter_upwards [htame 0, htame 1, ae_ray hk hF θ (z 0), ae_ray hk hF θ (z 1), hSe 0, hSe 1]
        with g t₀ t₁ n₀ n₁ ⟨j₀, e₀⟩ ⟨j₁, e₁⟩
      have eA : (Passage.ray ⊤ (z 0) (S 0 g) k θ).pos = pos (ray F θ (z 0) g) (z 0) := by
        rw [e₀]; exact funext fun t => n₀.pos_eq t
      have eB : (Passage.ray ⊤ (z 1) (S 1 g) k θ).pos = pos (ray F θ (z 0) g) (z 0) := by
        rw [e₁, hww]; exact funext fun t => n₁.pos_eq t
      exact stayTogether_self n₀ t₀ t₁ eA eB
    · have hfam : SameField (.plane (sd k).r) k (plaw (sd k)) z (fun _ => θ) id
          (fun g i => S i g) :=
        ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i⟩
      exact merged_stay_plane (.plane (sd k).r) rfl k (plaw (sd k)) z (fun _ => θ) id
        (fun g i => S i g) hfam hww
  have hrunP : ∀ᵐ g ∂plaw (sd k), ∀ W₀ W₁ : Window,
      Run (z 0) (z 1) ((ray F θ (z 0) g).exitPath W₀) ((ray F θ (z 1) g).exitPath W₁) := by
    filter_upwards [hpl, htame 0, htame 1, ae_ray hk hF θ (z 0), ae_ray hk hF θ (z 1),
      hSe 0, hSe 1] with g h1 t₀ t₁ n₀ n₁ ⟨j₀, e₀⟩ ⟨j₁, e₁⟩ W₀ W₁
    refine run_of_passages t₀ t₁ ?_ ?_ h1 (stp_of_nice n₀ W₀) (stp_of_nice n₁ W₁)
    · rw [e₀]; exact funext fun t => n₀.pos_eq t
    · rw [e₁]; exact funext fun t => n₁.pos_eq t
  -- the transfer to the field of the window, for countably many pairs of windows
  have hsample : ∀ i, HasLawOn P
      (fun x => (γ x i, moveField (around U (z i)) (z i) (θ * (sd k).σ) (h x)))
      (maximal (sd k) (around U (z i)) fun w => m (w + z i) + θ * (sd k).σ) := fun i => by
    have h1 := (hs i).2.2
    dsimp only at h1
    rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at h1
    exact h1
  have h1 : ∀ᵐ x ∂P, ∀ i, _ := ae_all_iff.2 fun i => proper_sample hk hPG
    (IGBlueprint.Lib.N30_2Around.properData_around (θ * (sd k).σ) hG hUt hc hm (hs i).1)
    (hsample i)
  have h2 : ∀ᵐ g ∂gffLaw U m, ∀ a b : Fin 2 → Finset (ℕ × ℕ), (∀ i, Pr (cw (a i)) (cw (b i))) →
      (∀ i, insideCompactly (cw (b i)) (around U (z i))) →
      let c := fun i => lg hk hPG (cw (a i)) (cw (b i)) (reduceField (sd k).r
        (restrictField (cw (b i)) (moveField (around U (z i)) (z i) (θ * (sd k).σ) g)))
      Run (z 0) (z 1) (c 0) (c 1) := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hab : (∀ i, Pr (cw (a i)) (cw (b i))) ∧
        ∀ i, insideCompactly (cw (b i)) (around U (z i))
    swap
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hab
    obtain ⟨hPr, hI⟩ := hab
    set O := uw z fun i => cw (b i) with hOdef
    have hO : insideCompactly O U := inside_uw hI
    have hOU : O ≤ U := subset_closure.trans hO.2
    have hne : (points O).Nonempty :=
      ⟨0 + z 0, maps_uw z _ 0 0 ((hPr 0).2.2.2.1.2 (subset_closure (hPr 0).1))⟩
    have key : ∀ᵐ g ∂plaw (sd k), Run (z 0) (z 1)
        (lg hk hPG (cw (a 0)) (cw (b 0)) (rd k (cw (b 0)) (z 0) (θ * (sd k).σ) (pf k O g)))
        (lg hk hPG (cw (a 1)) (cw (b 1)) (rd k (cw (b 1)) (z 1) (θ * (sd k).σ) (pf k O g))) := by
      filter_upwards [hrunP, ae_plane_local hk hPG hF θ (z 0),
        ae_plane_local hk hPG hF θ (z 1)] with g g1 g4 g5
      have e : ∀ i, rd k (cw (b i)) (z i) (θ * (sd k).σ) (pf k O g) =
          (nf (sd k).r (z i) (θ * (sd k).σ) g).part (cw (b i)) := fun i => by
        rw [part_nf hr]
        exact rd_pf hk hne le_top le_top (maps_top (z i)) (maps_uw z _ i) g
      rw [e 0, e 1, g4 _ _ (hPr 0), g5 _ _ (hPr 1)]
      exact g1 _ _
    filter_upwards [ae_local hk hG hm hO hne (p := fun H => Run (z 0) (z 1)
        (lg hk hPG (cw (a 0)) (cw (b 0)) (rd k (cw (b 0)) (z 0) (θ * (sd k).σ) H))
        (lg hk hPG (cw (a 1)) (cw (b 1)) (rd k (cw (b 1)) (z 1) (θ * (sd k).σ) H))) key]
      with g g1 _ _
    have e : ∀ i, rd k (cw (b i)) (z i) (θ * (sd k).σ) (pf k O g) = reduceField (sd k).r
        (restrictField (cw (b i)) (moveField (around U (z i)) (z i) (θ * (sd k).σ) g)) :=
      fun i => rd_pf hk hne hOU (subset_closure.trans (hI i).2) around_maps
        (maps_uw z (fun i => cw (b i)) i) g
    rw [e 0, e 1] at g1
    exact g1
  rw [← hh'.2] at h2
  filter_upwards [h1, ae_of_ae_map hh'.1 h2] with x h3 h4
  have hloc : ∀ i, ∀ s ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U (z i)) (γ x i),
      LocArc (IGBlueprint.Lib.N25_6Fin.posAt (around U (z i)) (γ x i)) s := fun i s hs => by
    have hp : IsPath (Passage.fromRay U (z i) (γ x i) (sd k) θ 0) := (h3 i).2.1.isPath
    refine LocArc.shiftBy (locArc_of (hp.arc s hs)) (-z i) ?_
    filter_upwards [(isOpen_alive (h3 i).2.1.walks).mem_nhds hs] with r hr
    rw [(h3 i).2.1.pos_eq hr, add_neg_cancel_right]
  have hrun : ∀ a₀ b₀ a₁ b₁ : Finset (ℕ × ℕ), Pr (cw a₀) (cw b₀) → Pr (cw a₁) (cw b₁) →
      insideCompactly (cw b₀) (around U (z 0)) → insideCompactly (cw b₁) (around U (z 1)) →
      Run (z 0) (z 1)
        (lg hk hPG (cw a₀) (cw b₀) (reduceField (sd k).r
          (restrictField (cw b₀) (moveField (around U (z 0)) (z 0) (θ * (sd k).σ) (h x)))))
        (lg hk hPG (cw a₁) (cw b₁) (reduceField (sd k).r
          (restrictField (cw b₁) (moveField (around U (z 1)) (z 1) (θ * (sd k).σ) (h x))))) := by
    intro a₀ b₀ a₁ b₁ p₀ p₁ i₀ i₁
    exact h4 ![a₀, a₁] ![b₀, b₁] (fun i => by fin_cases i; exacts [p₀, p₁])
      (fun i => by fin_cases i; exacts [i₀, i₁])
  show ∀ r ∈ (Passage.ray U (z 0) (γ x 0) k θ).I, ∀ r' ∈ (Passage.ray U (z 1) (γ x 1) k θ).I, _
  intro r hr r' hr'
  -- one stopped trace of each line, seen beyond the given time
  have one : ∀ i : Fin 2, ∀ v ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U (z i)) (γ x i),
      ∃ a b, Pr (cw a) (cw b) ∧ insideCompactly (cw b) (around U (z i)) ∧ ∃ T, v < T ∧
        Stp (Ray.stop (around U (z i)) (cw a) (γ x i)) T
          ((Ray.stop (around U (z i)) (cw a) (γ x i)).exitPath (cw a)) ∧
        ArcsTo (bare fun q => (Ray.stop (around U (z i)) (cw a) (γ x i)).η (min q T) + z i) T ∧
        EqOn (fun q => (Ray.stop (around U (z i)) (cw a) (γ x i)).η (min q T) + z i)
          (Passage.ray U (z i) (γ x i) k θ).pos (Iic T) := by
    intro i v hv
    have hzero : (0 : ℂ) ∈ points (around U (z i)) :=
      IGBlueprint.Lib.N25_1Fin.mem_around.2 (by rw [zero_add]; exact (hs i).1)
    obtain ⟨a, b, hPr, hI, -, T, hvT, hT, hS, -, hη⟩ := stop_facts_with (h3 i).1 (h3 i).2.1 hv
      (hloc i) (L := {0}) isCompact_singleton isConnected_singleton
      (singleton_subset_iff.2 hzero) (fun n _ => ⟨0, mem_insert _ _, rfl⟩)
    set e := Ray.stop (around U (z i)) (cw a) (γ x i) with he
    refine ⟨a, b, hPr, hI, T, hvT, hS, ⟨?_, fun s hs => ?_⟩, fun q hq => ?_⟩
    · exact (cont_pos hS (z i)).comp_continuous (continuous_id.min continuous_const)
        fun q => min_le_right q T
    · obtain ⟨d, hd, -, hinj⟩ := hS.arc s hs
      refine ⟨min d (T - s), lt_min hd (by linarith), fun p hp q hq hpq => ?_⟩
      have mem : ∀ y ∈ Icc (s - min d (T - s)) (s + min d (T - s)), y ∈ Icc (s - d) (s + d) ∧ y ≤ T :=
        fun y hy => ⟨⟨by linarith [hy.1, min_le_left d (T - s)],
          by linarith [hy.2, min_le_left d (T - s)]⟩, by linarith [hy.2, min_le_right d (T - s)]⟩
      refine hinj (mem p hp).1 (mem q hq).1 ?_
      have h1 : e.η (min p T) + z i = e.η (min q T) + z i := hpq
      rw [min_eq_left (mem p hp).2, min_eq_left (mem q hq).2] at h1
      exact add_right_cancel h1
    · have hq' : q ≤ T := hq
      show e.η (min q T) + z i = (Passage.ray U (z i) (γ x i) k θ).pos q
      rw [min_eq_left hq', hη q hq']
      exact ((h3 i).2.1.pos_eq (low_alive hT hq')).symm
  obtain ⟨a₀, b₀, p₀, i₀, T, rT, S₀, AA, eA⟩ := one 0 r hr
  obtain ⟨a₁, b₁, p₁, i₁, T', rT', S₁, AB, eB⟩ := one 1 r' hr'
  refine ⟨_, _, T, T', rT, rT', AA, AB, eA, eB, fun s t u₀ v₀ hsu hu htv hv hp => ?_⟩
  have run := hrun a₀ b₀ a₁ b₁ p₀ p₁ i₀ i₁
  have e0 := (h3 0).2.2 a₀ b₀ p₀ i₀
  have e1 := (h3 1).2.2 a₁ b₁ p₁ i₁
  erw [e0, e1] at run
  have pA : ∀ (w : ℂ) (e : PlaneRay) (T x y : ℝ), x < y → y ≤ T →
      (bare fun q => e.η (min q T) + w).piece x y = pc (pos e w) x y := by
    intro w e T x y hxy hy
    refine pc_congr (x := fun q => e.η (min q T) + w) hxy.le fun q hq => ?_
    show e.η (min q T) + w = e.η q + w
    rw [min_eq_left (hq.2.trans hy)]
  obtain ⟨u, v, huT, hvT, hsu', htv', hp', hpos', hend⟩ := run _ T _ T' S₀ S₁ s t u₀ v₀ hsu hu htv hv
    (by rw [← pA _ _ T s u₀ hsu hu, ← pA _ _ T' t v₀ htv hv]; exact hp)
  refine ⟨u, v, huT, hvT, hsu', htv', ?_, ?_, hend⟩
  · rw [pA _ _ T s u hsu' huT, pA _ _ T' t v htv' hvT]; exact hp'
  · show (Ray.stop (around U (z 0)) (cw a₀) (γ x 0)).η (min u T) + z 0
      = (Ray.stop (around U (z 1)) (cw a₁) (γ x 1)).η (min v T') + z 1
    rw [min_eq_left huT, min_eq_left hvT]; exact hpos'

end IGBlueprint.PrintedIV
