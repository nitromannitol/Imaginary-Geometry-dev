import IGBlueprint.Lib.N27_3FinRegs
import IGBlueprint.Lib.N27_3FinKode
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.Lib.N28_2FinRay

/-!
# Node 27.3: a frame gives a common stage and one component which contains both arcs

`exists_stage`: two rays and a compact region of the window belong to one common stage of the exhaustions.
`pos_read`, `hul_eq`: the position and the closed past of a passage read from a stage. `port_one`: a small half
disc at a new tip opens into the component which contains the arc right after the tip. `ported_of_frm`: both
tips of a frame open into one component, and this component contains both arcs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K12

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

theorem mem_around {U : Window} {w : ℂ} (hw : w ∈ points U) (z : ℂ) : w - z ∈ points (around U z) := by
  by_cases hU : U = ⊤
  · unfold around
    rw [ite_eq_left hU]
    trivial
  · rw [N25_6Fin.points_around hU]
    show w - z + z ∈ points U
    rwa [sub_add_cancel]

/-- **One common stage** for two rays and a compact region. -/
theorem exists_stage {U : Window} {z : Fin 2 → ℂ} {γ : Fin 2 → Ray} (hF : ∀ i, Fine (around U (z i)) (γ i))
    {D : Set ℂ} (hD : Bornology.IsBounded D) (hDU : closure D ⊆ points U) {k : ℝ} {θ S₁ : Fin 2 → ℝ}
    (h : ∀ i, S₁ i ∈ (Passage.ray U (z i) (γ i) k (θ i)).I) :
    ∃ n : ℕ, (∀ i, S₁ i ≤ Ray.endTime (around U (z i)) (γ i) n) ∧
      ∀ i, ∀ w ∈ closure D, w - z i ∈ points (exhauster (around U (z i)) n) := by
  have hmono : ∀ i, Monotone fun n => points (exhauster (around U (z i)) n) := fun i =>
    monotone_nat_of_le_succ fun n => (hF i).walks.nested n
  have key : ∀ i, ∃ n, ∀ w ∈ closure D, w - z i ∈ points (exhauster (around U (z i)) n) := by
    intro i
    have hc : Continuous fun w : ℂ => w - z i := by fun_prop
    obtain ⟨n, hn⟩ := hD.isCompact_closure.elim_directed_cover
      (fun n => (fun w : ℂ => w - z i) ⁻¹' points (exhauster (around U (z i)) n))
      (fun n => (exhauster (around U (z i)) n).isOpen.preimage hc)
      (fun w hw => by
        have h1 := mem_around (hDU hw) (z i)
        rw [← (hF i).cover] at h1
        obtain ⟨n, hn⟩ := mem_iUnion.1 h1
        exact mem_iUnion.2 ⟨n, hn⟩)
      (directed_of_isDirected_le fun a b hab => preimage_mono (hmono i hab))
    exact ⟨n, hn⟩
  choose N hN using key
  choose M hM using fun i => (show ∃ n, S₁ i ≤ Ray.endTime (around U (z i)) (γ i) n from h i)
  refine ⟨max (max (N 0) (N 1)) (max (M 0) (M 1)), fun i => (hM i).trans ((hF i).walks.past ?_).1,
    fun i w hw => hmono i ?_ (hN i w hw)⟩
  · refine le_trans ?_ (le_max_right _ _)
    fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]
  · refine le_trans ?_ (le_max_left _ _)
    fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

section Read

variable {U : Window} {z : ℂ} {γ : Ray} {k θ s u : ℝ} {n : ℕ}

/-- The position of the passage read from a stage. -/
theorem pos_read (hF : Fine (around U z) γ) (hu : u ≤ Ray.endTime (around U z) γ n) :
    (Passage.ray U z γ k θ).pos u = (γ n).η u + z := by
  show (Passage.fromRay U z γ (.flow k 0 0) θ 0).pos u = _
  rw [hF.pos_eq ⟨n, hu⟩, (hF.walks.read hu).2]

/-- The recorded past is the closed past of the passage. -/
theorem hul_eq (hF : Fine (around U z) γ) (hs : s ≤ Ray.endTime (around U z) γ n) :
    hul z (s, (γ n).absolute s) = (Passage.ray U z γ k θ).earlier s := by
  have hI : s ∈ N25_6Fin.Alive (around U z) γ := ⟨n, hs⟩
  have e : ∀ v ≤ s, ((γ n).absolute s).η v + z = (Passage.ray U z γ k θ).pos v := fun v hv => by
    rw [pos_read hF (hv.trans hs)]
    show (γ n).η (min s v) + z = _
    rw [min_eq_right hv]
  apply Subset.antisymm
  · rintro _ ⟨w, hw | ⟨v, hv, rfl⟩, rfl⟩
    · have : z ∈ (Passage.ray U z γ k θ).earlier s := hF.seed_mem hI
      rw [hw]; simpa using this
    · exact subset_closure ⟨v, ⟨N28_2Fin.low_alive hI hv, hv⟩, (e v hv).symm⟩
  · refine (hF.earlier_subset hI).trans (insert_subset ⟨0, mem_insert _ _, zero_add z⟩ ?_)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, mem_insert_of_mem _ ⟨v, hv, rfl⟩, e v hv⟩

end Read

section Bank

variable {z : ℂ} {r : Rcd}

theorem bank_cont (hg : r.2.geometricTo r.1) : ContinuousOn (N27_3Fin.bank z r) IGBlueprint.H := by
  have hH := N24_3Fin.hull_trace hg le_rfl
  have h1 : DifferentiableOn ℂ (fun u : ℂ => N24_3Fin.E (u - (r.2.U r.1 : ℂ))) IGBlueprint.H :=
    (N24_3Fin.E_diff.comp (differentiable_id.sub_const _)).differentiableOn
  exact ((hH.F_diff.comp h1 fun u hu => N27_3K2.E_punc hu _).add_const z).continuousOn

theorem bank_off (hg : r.2.geometricTo r.1) {u : ℂ} (hu : u ∈ IGBlueprint.H) :
    N27_3Fin.bank z r u ∉ hul z r := by
  have hH := N24_3Fin.hull_trace hg le_rfl
  rintro ⟨w, hw, e⟩
  have h1 := hH.F_mem (N27_3K2.E_punc hu (r.2.U r.1))
  have h2 : w = N24_3Fin.F (r.2.trace r.1) (N24_3Fin.E (u - (r.2.U r.1 : ℂ))) := add_right_cancel e
  rw [← h2] at h1
  exact N24_3Fin.Hull.ext_disjoint h1 hw

/-- **One tip.** A small half disc at a new tip opens into the component which contains the arc right after
the tip, for a closed set `K` off the tip. -/
theorem port_one {e : PlaneRay} {T s₀ s₁ : ℝ} (hN : New e s₀) (hg : e.geometricTo T) (h01 : s₀ < s₁)
    (h1 : s₁ ≤ T) {D K : Set ℂ} (hD : IsOpen D) (hK : IsClosed K) (htD : e.η s₀ + z ∈ D)
    (htK : e.η s₀ + z ∉ K) {m : ℂ} (harc : ∀ u ∈ Ioc s₀ s₁, e.η u + z ∈
      connectedComponentIn (D \ (hul z (s₀, e.absolute s₀) ∪ K)) m) :
    ∃ δ > 0, MapsTo (N27_3Fin.bank z (s₀, e.absolute s₀)) (IGBlueprint.H ∩ ball 0 δ)
      (connectedComponentIn (D \ (hul z (s₀, e.absolute s₀) ∪ K)) m) := by
  have hs := h01.le.trans h1
  set r : Rcd := (s₀, e.absolute s₀) with hr
  have hgr : r.2.geometricTo r.1 :=
    (N22_1Fin.SamePast.absolute e s₀).geometricTo (N30_1PastGeometry.geometricTo_mono hg hs)
  have htr : r.2.trace r.1 = e.trace s₀ := trace_absolute e s₀
  have hU : r.2.U r.1 = e.U s₀ := by show e.U (min s₀ s₀) = _; rw [min_self]
  have htip : tipOf z r = e.η s₀ + z := by show e.η (min s₀ s₀) + z = _; rw [min_self]
  have h2 := N27_3K2.bank_tendsto (z := z) hgr 0
  rw [N27_3K2.bank_tip hgr, htip, Complex.ofReal_zero] at h2
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h2 ((hD.sdiff hK).mem_nhds ⟨htD, htK⟩))
  refine ⟨δ, hδ, ?_⟩
  have hsub : N27_3Fin.bank z r '' (IGBlueprint.H ∩ ball 0 δ) ⊆ D \ (hul z r ∪ K) := by
    rintro _ ⟨u, hu, rfl⟩
    have h4 := h3 ⟨hu.2, hu.1⟩
    exact ⟨h4.1, fun h5 => h5.elim (bank_off hgr hu.1) h4.2⟩
  have hcon : IsPreconnected (N27_3Fin.bank z r '' (IGBlueprint.H ∩ ball 0 δ)) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image _
      ((bank_cont hgr).mono inter_subset_left)
  -- a point of the arc is a value of the chart
  obtain ⟨ρ, hρ, h6⟩ := hN.near_bank hg hs hδ
  have hc : ContinuousAt e.η s₀ := hg.2.2.1.continuousAt (Iic_mem_nhds (h01.trans_le h1))
  obtain ⟨u, hu1, hu2⟩ := (((hc.eventually (ball_mem_nhds _ hρ)).filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT h01)).exists
  have h7 := harc u hu2
  have h8 : e.η u ∉ e.trace s₀ := fun h => (connectedComponentIn_subset _ _ h7).2
    (Or.inl ⟨e.η u, by rw [htr]; exact h, rfl⟩)
  obtain ⟨v, hv, h9⟩ := h6 _ hu1 h8
  have h10 : N27_3Fin.bank z r v = e.η u + z := by
    show N24_3Fin.F (r.2.trace r.1) (N24_3Fin.E (v - (r.2.U r.1 : ℂ))) + z = _
    rw [htr, hU, h9]
  rw [connectedComponentIn_eq h7]
  exact mapsTo_iff_image_subset.2 (hcon.subset_connectedComponentIn ⟨v, hv, h10⟩ hsub)

end Bank

set_option linter.unusedVariables false in
/-- **Both tips of a frame open into one component, which contains both arcs.** -/
theorem ported_of_frm {k : ℝ} {U : Window} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {γ : Fin 2 → Ray}
    (hF : ∀ i, Fine (around U (z i)) (γ i)) {D : Set ℂ} (hD : IsOpen D) (hDU : closure D ⊆ points U)
    {S₀ S₁ : Fin 2 → ℝ} (h : Frm D (Passage.ray U (z 0) (γ 0) k (θ 0)) (Passage.ray U (z 1) (γ 1) k (θ 1))
      (S₀ 0) (S₁ 0) (S₀ 1) (S₁ 1)) {n : ℕ} (hn : ∀ i, S₁ i ≤ Ray.endTime (around U (z i)) (γ i) n)
    (hg : ∀ i, (γ i n).geometricTo (Ray.endTime (around U (z i)) (γ i) n)) (hN : ∀ i, New (γ i n) (S₀ i)) :
    let r : Fin 2 → Rcd := fun i => (S₀ i, (γ i n).absolute (S₀ i))
    ∃ q : ℚ × ℚ, Ported D z r (rq q) ∧
      ∀ i, ∀ u ∈ Ioc (S₀ i) (S₁ i), (γ i n).η u + z i ∈ chamber D z r (rq q) := by
  intro r
  have lt : ∀ i, S₀ i < S₁ i := Fin.forall_fin_two.2 ⟨h.lt, h.lt'⟩
  have hs : ∀ i, S₀ i ≤ Ray.endTime (around U (z i)) (γ i) n := fun i => (lt i).le.trans (hn i)
  have hr : ∀ i, hul (z i) (r i) = (Passage.ray U (z i) (γ i) k (θ i)).earlier (S₀ i) := fun i =>
    hul_eq (hF i) (hs i)
  have hp : ∀ i, ∀ u ≤ S₁ i, (Passage.ray U (z i) (γ i) k (θ i)).pos u = (γ i n).η u + z i := fun i u hu =>
    pos_read (hF i) (hu.trans (hn i))
  have hcl : ∀ i, IsClosed (hul (z i) (r i)) := fun i => by rw [hr i]; exact N28_2Fin.isClosed_earlier
  have hsub : ∀ i, ∀ u ∈ Icc (S₀ i) (S₁ i), (γ i n).η u + z i ∈ D := by
    refine Fin.forall_fin_two.2 ⟨fun u hu => ?_, fun u hu => ?_⟩ <;> rw [← hp _ u hu.2]
    exacts [h.sub ⟨u, hu, rfl⟩, h.sub' ⟨u, hu, rfl⟩]
  have hoff : ∀ i, ∀ u ∈ Ioc (S₀ i) (S₁ i), (γ i n).η u + z i ∉ hul (z i) (r i) := by
    refine Fin.forall_fin_two.2 ⟨fun u hu => ?_, fun u hu => ?_⟩ <;> rw [← hp _ u hu.2, hr]
    exacts [disjoint_left.1 h.off ⟨u, hu, rfl⟩, disjoint_left.1 h.off' ⟨u, hu, rfl⟩]
  have hcross : ∀ i, ∀ u ∈ Icc (S₀ i) (S₁ i), (γ i n).η u + z i ∉ hul (z i.rev) (r i.rev) := by
    refine Fin.forall_fin_two.2 ⟨fun u hu => ?_, fun u hu => ?_⟩ <;> rw [← hp _ u hu.2, hr]
    exacts [disjoint_left.1 h.cross ⟨u, hu, rfl⟩, disjoint_left.1 h.cross' ⟨u, hu, rfl⟩]
  have hun : ∀ i, hul (z 0) (r 0) ∪ hul (z 1) (r 1) = hul (z i) (r i) ∪ hul (z i.rev) (r i.rev) :=
    Fin.forall_fin_two.2 ⟨rfl, union_comm _ _⟩
  have htip : ∀ i, tipOf (z i) (r i) = (γ i n).η (S₀ i) + z i := fun i => by
    show (γ i n).η (min (S₀ i) (S₀ i)) + z i = _
    rw [min_self]
  have hO : IsOpen (D \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1))) := hD.sdiff ((hcl 0).union (hcl 1))
  obtain ⟨s, hs', t, ht', hst⟩ := h.meet
  rw [hp 0 s hs'.2.le, hp 1 t ht'.2.le] at hst
  set m := (γ 0 n).η s + z 0 with hm
  have hmA : ∀ i, m ∈ (fun u => (γ i n).η u + z i) '' Ioc (S₀ i) (S₁ i) :=
    Fin.forall_fin_two.2 ⟨⟨s, ⟨hs'.1, hs'.2.le⟩, rfl⟩, ⟨t, ⟨ht'.1, ht'.2.le⟩, hst.symm⟩⟩
  have harc : ∀ i, ∀ u ∈ Ioc (S₀ i) (S₁ i), (γ i n).η u + z i ∈
      connectedComponentIn (D \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1))) m := by
    intro i u hu
    have h1 : IsPreconnected ((fun u => (γ i n).η u + z i) '' Ioc (S₀ i) (S₁ i)) :=
      isPreconnected_Ioc.image _ (((hg i).2.2.1.mono fun v hv => hv.2.trans (hn i)).add continuousOn_const)
    refine h1.subset_connectedComponentIn (hmA i) ?_ ⟨u, hu, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    have hv' := Ioc_subset_Icc_self hv
    rw [hun i]
    exact ⟨hsub i v hv', fun h2 => h2.elim (hoff i v hv) (hcross i v hv')⟩
  have hmm : m ∈ connectedComponentIn (D \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1))) m := by
    obtain ⟨u, hu, he⟩ := hmA 0
    have h1 := harc 0 u hu
    beta_reduce at he
    rwa [he] at h1
  obtain ⟨q, hq⟩ := exists_rq hO.connectedComponentIn ⟨m, hmm⟩
  have hch : chamber D z r (rq q) = connectedComponentIn (D \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1))) m :=
    (connectedComponentIn_eq hq).symm
  have h0 : ∀ i, S₀ i ∈ Icc (S₀ i) (S₁ i) := fun i => ⟨le_rfl, (lt i).le⟩
  refine ⟨q, ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_, fun i => ?_⟩, fun i u hu => ?_⟩
  · exact (N22_1Fin.SamePast.absolute (γ i n) (S₀ i)).geometricTo
      (N30_1PastGeometry.geometricTo_mono (hg i) (hs i))
  · rw [htip]; exact hsub i _ (h0 i)
  · rw [htip]; exact hcross i _ (h0 i)
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rw [hr]
    exacts [h.reach, h.reach']
  · rw [hch, hun i]
    refine port_one (hN i) (hg i) (lt i) (hn i) hD (hcl i.rev) (hsub i _ (h0 i)) (hcross i _ (h0 i))
      fun u hu => ?_
    have h1 := harc i u hu
    rwa [hun i] at h1
  · rw [hch]; exact harc i u hu

end IGBlueprint.Lib.N27_3K12
