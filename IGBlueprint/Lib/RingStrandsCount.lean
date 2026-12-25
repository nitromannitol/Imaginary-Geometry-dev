import IGBlueprint.Lib.RingStrandsDef

/-!
# The count of the strands which cross a ring

The ring is covered by finitely many small discs around its middle circle. In each of these discs the lines are those of
one plane field, so finitely many lines from one dyadic level receive all the dyadic lines which start there. A strand
which crosses the ring is followed by a dyadic line up to the exit from one of the discs, hence it runs along one of
these finitely many lines up to the exit. Two strands which run along the same line share a directed arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N28_2Fin (Co Fol)

/-- The first exit is unique. -/
theorem ExitAt.unique {x : ℝ → ℂ} {V : Set ℂ} {T T' : ℝ} (h : ExitAt x V T) (h' : ExitAt x V T') : T = T' := by
  rcases lt_trichotomy T T' with hlt | heq | hlt
  · exact absurd (h'.2 T hlt) h.1
  · exact heq
  · exact absurd (h.2 T' hlt) h'.1

/-- `σ` ends by running along `x` up to the time `T` of `x`. -/
def EndsOn (σ x : ℝ → ℂ) (T : ℝ) : Prop :=
  ∃ t e φ, 0 < t ∧ t < e ∧ e ≤ 1 ∧ Fol σ x t e φ ∧ φ e = T

/-- Two paths which end on the same line at the same time share a directed arc. -/
theorem share_of_endsOn {σ σ' x : ℝ → ℂ} {T : ℝ} (h : EndsOn σ x T) (h' : EndsOn σ' x T) : Share σ σ' := by
  obtain ⟨t, e, φ, ht, hte, he, hf, hfe⟩ := h
  obtain ⟨t', e', φ', ht', hte', he', hf', hfe'⟩ := h'
  have h1 : φ t < T := hfe ▸ hf.mono ⟨le_rfl, hte.le⟩ ⟨hte.le, le_rfl⟩ hte
  have h2 : φ' t' < T := hfe' ▸ hf'.mono ⟨le_rfl, hte'.le⟩ ⟨hte'.le, le_rfl⟩ hte'
  set a := (max (φ t) (φ' t') + T) / 2 with ha
  have hm : max (φ t) (φ' t') < T := max_lt h1 h2
  have haT : a < T := by rw [ha]; linarith
  have h1a : φ t ≤ a := by rw [ha]; linarith [le_max_left (φ t) (φ' t')]
  have h2a : φ' t' ≤ a := by rw [ha]; linarith [le_max_right (φ t) (φ' t')]
  obtain ⟨r, hr, hra⟩ := intermediate_value_Icc hte.le hf.cont ⟨h1a, hfe.symm ▸ haT.le⟩
  obtain ⟨r', hr', hra'⟩ := intermediate_value_Icc hte'.le hf'.cont ⟨h2a, hfe'.symm ▸ haT.le⟩
  have hre : r < e := lt_of_le_of_ne hr.2 fun c => by rw [c, hfe] at hra; exact haT.ne' hra
  have hre' : r' < e' := lt_of_le_of_ne hr'.2 fun c => by rw [c, hfe'] at hra'; exact haT.ne' hra'
  set u := (r + e) / 2 with hu
  have hru : r < u := by rw [hu]; linarith
  have hue : u < e := by rw [hu]; linarith
  have hsub : Icc r u ⊆ Icc t e := Icc_subset_Icc hr.1 hue.le
  have himg : ∀ v ∈ Icc r u, φ v ∈ φ' '' Icc t' e' := fun v hv => by
    refine intermediate_value_Icc hte'.le hf'.cont ⟨?_, ?_⟩
    · exact h2a.trans (hra ▸ hf.mono.monotoneOn hr (hsub hv) hv.1)
    · rw [hfe', ← hfe]
      exact hf.mono.monotoneOn (hsub hv) ⟨hte.le, le_rfl⟩ (hsub hv).2
  set ρ : ℝ → ℝ := fun v => Function.invFunOn φ' (Icc t' e') (φ v) with hρ
  have hρm : ∀ v ∈ Icc r u, ρ v ∈ Icc t' e' := fun v hv => Function.invFunOn_mem (himg v hv)
  have hρv : ∀ v ∈ Icc r u, φ' (ρ v) = φ v := fun v hv => Function.invFunOn_eq (himg v hv)
  have hρr : ρ r = r' := by
    have hr0 : r ∈ Icc r u := ⟨le_rfl, hru.le⟩
    exact hf'.mono.injOn (hρm r hr0) hr' (by rw [hρv r hr0, hra, hra'])
  have hcont : ContinuousOn ρ (Icc r u) := by
    have hemb : IsClosedEmbedding fun v : Icc t' e' => φ' v :=
      Continuous.isClosedEmbedding hf'.cont.domRestrict fun p q hpq =>
        Subtype.ext (hf'.mono.injOn p.2 q.2 hpq)
    let ρ' : Icc r u → Icc t' e' := fun v => ⟨ρ v, hρm v v.2⟩
    have hρ' : Continuous ρ' := by
      refine hemb.isEmbedding.continuous_iff.2 ?_
      have : ((fun v : Icc t' e' => φ' v) ∘ ρ') = fun v : Icc r u => φ v := funext fun v => hρv v v.2
      rw [this]
      exact (hf.cont.mono hsub).domRestrict
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hρ')
  have hmono : StrictMonoOn ρ (Icc r u) := fun p hp q hq hpq => by
    have h3 := hf.mono (hsub hp) (hsub hq) hpq
    rw [← hρv p hp, ← hρv q hq] at h3
    exact (hf'.mono.lt_iff_lt (hρm p hp) (hρm q hq)).1 h3
  refine ⟨r, ⟨ht.trans_le hr.1, hre.trans_le he⟩, r', ⟨ht'.trans_le hr'.1, hre'.trans_le he'⟩,
    u, hru, ρ, hρr, hcont, hmono, fun v hv => ?_⟩
  rw [← hf'.pos _ (hρm v hv), hρv v hv, hf.pos v (hsub hv)]

/-- Finitely many small discs in the ring cover its middle circle. -/
theorem ring_discs {U : Window} {c : ℂ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) (hc : closedBall c r₂ ⊆ points U) :
    ∃ s : ℝ, 0 < s ∧ ∃ S : Finset ℂ, (∀ o ∈ S, GoodDisc U o s) ∧
      (∀ o ∈ S, ∀ x ∈ closedBall o (4 * s), r₁ < dist x c ∧ dist x c < r₂) ∧
      ∀ x, dist x c = (r₁ + r₂) / 2 → ∃ o ∈ S, x ∈ ball o (2 * s) := by
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0 : ℝ) < (r₂ - r₁) / 14 by linarith)
  set s : ℝ := (q : ℝ) with hs
  set m := (r₁ + r₂) / 2 with hm
  let I := {o : ℂ // ratPoint o ∧ |dist o c - m| < s}
  have hdense : ∀ w : ℂ, ∃ o, ratPoint o ∧ dist o w < s := fun w => by
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show w.re - s / 2 < w.re by linarith)
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show w.im - s / 2 < w.im by linarith)
    refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, ⟨a, b, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |((a : ℂ) + (b : ℂ) * Complex.I - w).re| < s / 2 := by
      simp [abs_lt]; constructor <;> linarith
    have e2 : |((a : ℂ) + (b : ℂ) * Complex.I - w).im| < s / 2 := by
      simp [abs_lt]; constructor <;> linarith
    linarith
  have hcover : sphere c m ⊆ ⋃ o : I, ball (o : ℂ) (2 * s) := fun w hw => by
    obtain ⟨o, ho, hd⟩ := hdense w
    have h1 : |dist o c - m| < s := by
      rw [← mem_sphere.1 hw]
      exact (abs_dist_sub_le o w c).trans_lt hd
    refine mem_iUnion.2 ⟨⟨o, ho, h1⟩, ?_⟩
    rw [mem_ball, dist_comm]
    linarith
  obtain ⟨S, hS⟩ := (isCompact_sphere c m).elim_finite_subcover _ (fun _ => isOpen_ball) hcover
  have hin : ∀ o : I, ∀ x ∈ closedBall (o : ℂ) (6 * s), r₁ < dist x c ∧ dist x c < r₂ := fun o x hx => by
    have h1 := abs_lt.1 o.2.2
    have h2 := dist_triangle x (o : ℂ) c
    have h3 := dist_triangle (o : ℂ) x c
    rw [mem_closedBall] at hx
    rw [dist_comm (o : ℂ) x] at h3
    constructor <;> linarith [h1.1, h1.2]
  refine ⟨s, hq0, S.image Subtype.val, fun o ho => ?_, fun o ho x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 ho
    refine ⟨o.2.1, ⟨q, rfl⟩, hq0, ?_⟩
    have h6 : (6 * s) ≠ 0 := by positivity
    have e : points (ballWin (o : ℂ) (6 * s)) = ball (o : ℂ) (6 * s) := isOpen_ball.interior_eq
    rw [insideCompactly, e, closure_ball _ h6]
    exact ⟨isCompact_closedBall _ _, fun x hx => hc (mem_closedBall.2 (hin o x hx).2.le)⟩
  · obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 ho
    exact hin o x (closedBall_subset_closedBall (by linarith) hx)
  · obtain ⟨o, ho, hx'⟩ := mem_iUnion₂.1 (hS (mem_sphere.2 hx))
    exact ⟨o, Finset.mem_image_of_mem _ ho, hx'⟩

/-- A strand meets the middle circle of its ring. -/
theorem Strand.meets {U : Window} {z : ℕ → ℂ} {X : ℕ → ℝ → ℂ} {c : ℂ} {r₁ r₂ : ℝ} {σ : ℝ → ℂ}
    (h : Strand U z X c r₁ r₂ σ) (hr : r₁ < r₂) : ∃ t ∈ Ioo (0 : ℝ) 1, dist (σ t) c = (r₁ + r₂) / 2 := by
  have hf : ContinuousOn (fun t => dist (σ t) c) (Icc 0 1) := (continuous_id.dist continuous_const).comp_continuousOn h.cont
  have key : (r₁ + r₂) / 2 ∈ (fun t => dist (σ t) c) '' Icc 0 1 := by
    rcases h.ends with ⟨a, b⟩ | ⟨a, b⟩
    · refine intermediate_value_Icc zero_le_one hf ⟨?_, ?_⟩ <;> simp only [a, b] <;> linarith
    · refine intermediate_value_Icc' zero_le_one hf ⟨?_, ?_⟩ <;> simp only [a, b] <;> linarith
  obtain ⟨t, ht, e⟩ := key
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, e⟩
  · rintro rfl
    rcases h.ends with ⟨a, -⟩ | ⟨a, -⟩ <;> simp only [a] at e <;> linarith
  · rintro rfl
    rcases h.ends with ⟨-, b⟩ | ⟨-, b⟩ <;> simp only [b] at e <;> linarith

/-- If `σ` follows the line from `p` to the exit from `V`, and this line merges in `K` with the line `y`, then `σ` ends
on `y` at the exit of `y`. -/
theorem endsOn_hub {σ x p y : ℝ → ℂ} {V K : Set ℂ} {t e : ℝ} {τ : ℝ → ℝ} (ht : 0 < t) (hte : t < e) (he : e ≤ 1)
    (hf : Fol σ x t e τ) (hx : ExitAt x V (τ e)) (hsame : SameTo x p V) (hJ : Joined p y K) (hKV : K ⊆ V) :
    ∃ T, ExitAt y V T ∧ EndsOn σ y T := by
  obtain ⟨T, T', hT, hT', η, hη⟩ := hsame
  obtain rfl : T = τ e := hT.unique hx
  obtain ⟨s₁, s₂, ⟨f, hfm⟩, hK1, hK2⟩ := hJ
  have hs1 : s₁ < T' := by
    by_contra hcon
    exact hT'.1 (hKV (hK1 T' (not_lt.1 hcon)))
  set T'' : ℝ := ((f ⟨T', hs1.le⟩ : Ici s₂) : ℝ) with hT''
  have hy : ExitAt y V T'' := by
    refine ⟨?_, fun r hr => ?_⟩
    · rw [hT'', hfm]
      exact hT'.1
    · rcases le_or_gt r s₂ with h | h
      · exact hKV (hK2 r h)
      · set v := f.symm ⟨r, h.le⟩ with hv
        have hfv : f v = ⟨r, h.le⟩ := f.apply_symm_apply _
        have hvT : v < (⟨T', hs1.le⟩ : Ici s₁) := by
          rw [← f.lt_iff_lt, hfv]
          exact hr
        have : y r = p v := by
          have := hfm v
          rwa [hfv] at this
        rw [this]
        exact hT'.2 _ hvT
  refine ⟨T'', hy, ?_⟩
  -- the two changes of time, as functions on the whole line
  set F : ℝ → ℝ := fun u => η ⟨min u (τ e), mem_Iic.2 (min_le_right u (τ e))⟩ with hF
  set G : ℝ → ℝ := fun v => f ⟨max v s₁, mem_Ici.2 (le_max_right v s₁)⟩ with hG
  have hFc : Continuous F :=
    continuous_subtype_val.comp (η.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _))
  have hGc : Continuous G :=
    continuous_subtype_val.comp (f.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _))
  have hτe : ∀ r ∈ Icc t e, τ r ≤ τ e := fun r hr => hf.mono.monotoneOn hr ⟨hte.le, le_rfl⟩ hr.2
  have hFval : ∀ u, u ≤ τ e → p (F u) = x u := fun u hu => by
    have h := hη ⟨min u (τ e), mem_Iic.2 (min_le_right u (τ e))⟩
    simp only [hF]
    simpa only [min_eq_left hu] using h
  have hFmono : ∀ u v, u < v → v ≤ τ e → F u < F v := fun u v huv hv => by
    refine Subtype.coe_lt_coe.2 (η.strictMono (Subtype.mk_lt_mk.2 ?_))
    rwa [min_eq_left (huv.le.trans hv), min_eq_left hv]
  have hFe : F (τ e) = T' := by
    have htop : (⟨min (τ e) (τ e), mem_Iic.2 (min_le_right (τ e) (τ e))⟩ : Iic (τ e)) = ⊤ := Subtype.ext (min_self _)
    show ((η ⟨min (τ e) (τ e), _⟩ : Iic T') : ℝ) = T'
    rw [htop, η.map_top]
    rfl
  have hGval : ∀ v, s₁ ≤ v → y (G v) = p v := fun v hv => by
    have h := hfm ⟨max v s₁, mem_Ici.2 (le_max_right v s₁)⟩
    simp only [hG]
    simpa only [max_eq_left hv] using h
  have hGmono : ∀ u v, s₁ ≤ u → u < v → G u < G v := fun u v hu huv => by
    refine Subtype.coe_lt_coe.2 (f.strictMono (Subtype.mk_lt_mk.2 ?_))
    rwa [max_eq_left hu, max_eq_left (hu.trans huv.le)]
  have hGe : G T' = T'' := by
    have : (⟨max T' s₁, mem_Ici.2 (le_max_right T' s₁)⟩ : Ici s₁) = ⟨T', hs1.le⟩ := Subtype.ext (max_eq_left hs1.le)
    show ((f ⟨max T' s₁, _⟩ : Ici s₂) : ℝ) = T''
    rw [this]
  have hFτ : ContinuousOn (fun r => F (τ r)) (Icc t e) := hFc.comp_continuousOn hf.cont
  have hev : ∀ᶠ r in 𝓝[<] e, s₁ < F (τ r) ∧ t < r := by
    have h1 : Tendsto (fun r => F (τ r)) (𝓝[<] e) (𝓝 T') := by
      have h2 : Tendsto (fun r => F (τ r)) (𝓝[<] e) (𝓝 (F (τ e))) :=
        (hFτ e ⟨hte.le, le_rfl⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hte))
      rwa [hFe] at h2
    exact (h1.eventually_const_lt hs1).and (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hte))
  obtain ⟨t₁, ⟨hs, htt⟩, ht1e⟩ := (hev.and (eventually_mem_nhdsWithin (a := e) (s := Iio e))).exists
  have hsub : Icc t₁ e ⊆ Icc t e := Icc_subset_Icc htt.le le_rfl
  have hlate : ∀ r ∈ Icc t₁ e, s₁ < F (τ r) := fun r hr => by
    rcases eq_or_lt_of_le hr.1 with h | h
    · exact h ▸ hs
    · have h1 := hf.mono (hsub ⟨le_rfl, hr.1.trans hr.2⟩) (hsub hr) h
      exact hs.trans (hFmono _ _ h1 (hτe r (hsub hr)))
  refine ⟨t₁, e, fun r => G (F (τ r)), ht.trans htt, ht1e, he,
    ⟨hGc.comp_continuousOn (hFτ.mono hsub), ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    exact hGmono _ _ (hlate a ha).le (hFmono _ _ (hf.mono (hsub ha) (hsub hb) hab) (hτe b (hsub hb)))
  · intro r hr
    rw [hGval _ (hlate r hr).le, hFval _ (hτe r (hsub hr)), hf.pos r (hsub hr)]
  · show G (F (τ e)) = T''
    rw [hFe, hGe]

/-- **Piece 4.** The strands which cross a ring and pairwise share no directed arc are boundedly many. -/
theorem cross_le (h : HelperFollows) : CrossLe := by
  intro U z X hD hdy c r₁ r₂ h0 hr hc
  obtain ⟨s, hs0, S, hS, hring, hcov⟩ := ring_discs hr hc
  have hL : ∀ o : S, ∃ L : ℂ → ℝ → ℂ, Lines L (range z) ∧
      ∀ i, z i ∈ ball o.1 (4 * s) → SameTo (X i) (L (z i)) (ball o.1 (4 * s)) := fun o => hD o.1 s (hS o.1 o.2)
  choose L hL hsame using hL
  have hl : ∀ o : S, ∃ l, ∀ m, ∀ x ∈ mesh m, ‖x‖ ≤ ‖o.1‖ + 2 * s →
      ∃ y ∈ mesh l, Joined (L o x) (L o y) (closedBall x s) := fun o =>
    exists_hub (hL o).tame (hL o).hub _ hs0
  choose l hl using hl
  have hfin : ∀ o : S, (mesh (l o) ∩ closedBall o.1 (3 * s)).Finite := fun o =>
    (finite_mesh (l o) (‖o.1‖ + 3 * s)).subset
      (inter_subset_inter_right _ (closedBall_subset_closedBall' (by rw [dist_zero_right, add_comm])))
  refine ⟨Fintype.card (Σ o : S, (hfin o).toFinset), fun n σ hσ hshare => ?_⟩
  have hend : ∀ i : Fin n, ∃ a : (Σ o : S, (hfin o).toFinset), ∃ T,
      ExitAt (L a.1 a.2) (ball a.1.1 (4 * s)) T ∧ EndsOn (σ i) (L a.1 a.2) T := by
    intro i
    obtain ⟨t, ht, hm⟩ := (hσ i).meets hr
    obtain ⟨o, ho, hto⟩ := hcov _ hm
    set A := Icc t 1 ∩ σ i ⁻¹' (ball o (4 * s))ᶜ with hA
    have hcl : IsClosed A := ((hσ i).cont.mono (Icc_subset_Icc ht.1.le le_rfl)).preimage_isClosed_of_isClosed
      isClosed_Icc isOpen_ball.isClosed_compl
    have h1A : (1 : ℝ) ∈ A := by
      refine ⟨⟨ht.2.le, le_rfl⟩, fun h1 => ?_⟩
      have h2 := hring o ho _ (ball_subset_closedBall h1)
      rcases (hσ i).ends with ⟨-, b⟩ | ⟨-, b⟩
      · exact h2.2.ne b
      · exact h2.1.ne' b
    have hbdd : BddBelow A := ⟨t, fun x hx => hx.1.1⟩
    have heA : sInf A ∈ A := hcl.csInf_mem ⟨1, h1A⟩ hbdd
    set e := sInf A with he
    have htb : σ i t ∈ ball o (4 * s) := ball_subset_ball (by linarith) hto
    have hte : t < e := lt_of_le_of_ne heA.1.1 fun c => heA.2 (c ▸ htb)
    have hin : ∀ r ∈ Ico t e, σ i r ∈ ball o (4 * s) := fun r hr' => by
      by_contra hcon
      exact absurd (csInf_le hbdd ⟨⟨hr'.1, hr'.2.le.trans heA.1.2⟩, hcon⟩) (not_le.2 hr'.2)
    have hsegm : ∀ r ∈ Ico t e, Segm U z X (σ i) r := fun r hr' =>
      (hσ i).segm r ⟨ht.1.trans_le hr'.1, hr'.2.trans_le heA.1.2⟩
    obtain ⟨j, hjd, hjo, t₀, ht₀, τ, hfol, hexit⟩ := h U z X hD hdy o s (hS o ho) (σ i) t e hte
      ((hσ i).cont.mono (Icc_subset_Icc ht.1.le heA.1.2)) hsegm hto hin heA.2
    obtain ⟨-, m, a, b, hz⟩ := hjd
    have hpn : ‖z j‖ ≤ ‖o‖ + 2 * s := by
      have h1 := norm_le_insert' (z j) o
      rw [← dist_eq_norm] at h1
      linarith [mem_ball.1 hjo]
    obtain ⟨y, hy, hJ⟩ := hl ⟨o, ho⟩ m (z j) ⟨a, b, hz⟩ hpn
    have hyp : y ∈ closedBall (z j) s :=
      hJ.symm.start_mem isClosed_closedBall ((hL ⟨o, ho⟩).tame.ridge (l ⟨o, ho⟩) y hy).bot
    have hyo : y ∈ closedBall o (3 * s) := by
      rw [mem_closedBall] at hyp ⊢
      linarith [dist_triangle y (z j) o, mem_ball.1 hjo]
    have hKV : closedBall (z j) s ⊆ ball o (4 * s) := closedBall_subset_ball' (by linarith [mem_ball.1 hjo])
    have hzj : z j ∈ ball o (4 * s) := ball_subset_ball (by linarith) hjo
    obtain ⟨T, hT, hE⟩ := endsOn_hub (ht.1.trans ht₀.1) ht₀.2 heA.1.2 hfol hexit (hsame ⟨o, ho⟩ j hzj) hJ hKV
    exact ⟨⟨⟨o, ho⟩, ⟨y, (hfin ⟨o, ho⟩).mem_toFinset.2 ⟨hy, hyo⟩⟩⟩, T, hT, hE⟩
  choose a T hT hE using hend
  by_contra hcon
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simpa using not_le.1 hcon)
  have key : ∀ b : (Σ o : S, (hfin o).toFinset), a i = b → a j = b → False := fun b hi hj => by
    have h1 := hT i
    have h2 := hE i
    have h3 := hT j
    have h4 := hE j
    rw [hi] at h1 h2
    rw [hj] at h3 h4
    rw [h1.unique h3] at h2
    exact hshare i j hij (share_of_endsOn h2 h4)
  exact key (a j) e rfl

end IGBlueprint.Lib.RingStrands
