import IGBlueprint.Lib.N48_5FinScl

/-!
# Node 48.5: the order of the rooted filling at the point `i`

`rooted_order`: for the rooted filling with the clause `nestedPlain`, almost every point is before `i` iff the rule of the root says so. The cuts of the
branch to `i` at the good levels of `Cen.exists_levels` exhaust the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_5Fin.Rot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_2Fin IGBlueprint.Lib.N48_5Fin.Cen
open IGBlueprint.Lib.N49_1Fin (Cts RT given_ac crd_of crd_eq pt_inj)

variable {K : ℝ} {s : Side}

/-- The choice of the rooted filling. -/
theorem rf_spec (S : N49_2Fin.Steps) (hK : narrow K) (s : Side) : N49_2Fin.rooted K s (rootFillN K s) ∧ nestedPlain K s (rootFillN K s) :=
  have h : N49_2Fin.rooted K s (rootFillN K s) := Classical.epsilon_spec (p := N49_2Fin.rooted K s) ((nested_of S hK).imp fun _ h => h.1)
  ⟨h, nested_of_rooted h⟩

/-- The rule at the centre of the cut, in the field after the cut. -/
theorem centre_ae (S : N49_2Fin.Steps) (hK : narrow K) {q : ℂ} (hq : q ∈ H) {ε : ℝ} (hε : ε ∈ Ioo 0 fullTurn) (hg : Gd K (cen s ε)) :
    ∀ᵐ g ∂JR K s, (cr K s q g (tcut K s q ε g)).separated →
      ∀ᵐ w ∂HA, (Prior (plainFill K ((cr K s q g (tcut K s q ε g)).field K g)) w (cen s ε) ↔ Rule K (cen s ε) w ((cr K s q g (tcut K s q ε g)).field K g)) := by
  obtain ⟨hGv, -⟩ := S.markov K s hK q hq _ (tcut_stop (s := s) S.h35 hK hq hε)
  exact ae_imp_of_ae_restrict (given_ac hGv hg)

theorem tcut_mono {q : ℂ} {ε δ : ℝ} {g : HField} (hε : 0 < ε) (hεδ : ε ≤ δ) (h : FineR s q (RR K s q g) ∧ ∃ t, gy s (RR K s q g) t = ε)
    (h' : FineR s q (RR K s q g) ∧ ∃ t, gy s (RR K s q g) t = δ) : tcut K s q ε g ≤ tcut K s q δ g := by
  rw [tcut_eq, tcut_eq]
  refine (hitU_le h.1.gy_cont h.1.gy_zero hε h.2).2 ⟨_, le_rfl, ?_⟩
  rw [hitU_mem h.1.gy_cont h'.2]; exact hεδ

/-- **The order of the rooted filling at `i`.** -/
theorem rooted_order (S6 : N36_2Fin.Steps) (hK : narrow K) (s : Side) : ∀ᵐ h ∂s.rootLaw K, Loop ((rootFillN K s h).map exchange) ∧
    ∀ᵐ w ∂HA, (Prior ((rootFillN K s h).map exchange) w Complex.I ↔ RuleR K s Complex.I w (rootSigned K 0 h)) := by
  have S := steps_of S6
  obtain ⟨hG, hN⟩ := rf_spec S hK s
  obtain ⟨ε, hε, hεl, hgd⟩ := exists_levels S6 S hK s
  have h1 := ae_all_iff.2 fun n : ℕ => hN Complex.I I_mem _ (hε n)
  have h2 := pull0 S hK (ae_all_iff.2 fun n : ℕ => cutL_ae (s := s) S hK I_mem (hε n))
  have h3 := pull0 S hK (ae_all_iff.2 fun n : ℕ => centre_ae (s := s) S hK I_mem (hε n) (hgd n))
  have h4 := pull0 S hK (ae_all_iff.2 fun n : ℕ => tcut_ae (s := s) S.h35 hK I_mem (hε n))
  have h5 := pull0 S hK (ae_all_iff.2 fun n : ℕ => tcut_ae (s := s) S.h35 hK I_mem (lv_mem n))
  filter_upwards [sorted_of_nested S hK hG hN, h1, h2, h3, h4, h5, pull0 S hK (S.time K s hK _ I_mem).2] with h ⟨hL, _⟩ b c d f f' ⟨e1, _, e2⟩
  refine ⟨hL, ?_⟩
  set g := rootSigned K 0 h with hg
  set A := (rootFillN K s h).map exchange with hA
  have hF : FineR s Complex.I (RR K s Complex.I g) := (f 0).1
  have hT' : Tendsto (fun n : ℕ => tcut K s Complex.I ((n:ℝ)+1)⁻¹ g) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e2 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [e1] with n hn
    exact csInf_le (OrderBot.bddBelow _) hn
  have hT : Tendsto (fun n : ℕ => tcut K s Complex.I (ε n) g) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => absurd ha not_lt_zero, fun a ha => ?_⟩
    obtain ⟨m, hm⟩ := (hT'.eventually (gt_mem_nhds ha)).exists
    filter_upwards [hεl.eventually (gt_mem_nhds (lv_mem m).1)] with n hn
    exact (tcut_mono (hε n).1 hn.le (f n) (f' m)).trans_lt hm
  set cc : ℕ → OneCut := fun n => cr K s Complex.I g (tcut K s Complex.I (ε n) g) with hcc
  have hch : ∀ n, (cc n).v ∈ H ∧ Extended (cc n).f half (cc n).U ∧ (cc n).f (pt (cc n).v) = pt (cc n).u ∧ (cc n).U ⊆ half :=
    fun n => S.chart s _ (RR K s Complex.I g) _ I_mem hF (c n).sep
  have key : ∀ n, ∀ᵐ w ∂HA, w ∈ localCoord (cc n).f '' H → (Prior A w Complex.I ↔ RuleR K s Complex.I w g) := fun n => by
    refine ae_fwd1 (p := fun w => Prior A w Complex.I ↔ RuleR K s Complex.I w g) (crd_of (hch n).2.1 (hch n).2.2.2) ?_
    filter_upwards [d n (c n).sep, N36_2Fin.Fub.HA_mem] with w h6 hw
    have hz := cen_mem (s := s) (hε n)
    have ec : (cc n).v = cen s (ε n) := (c n).cen
    have e3 : localCoord (cc n).f (cen s (ε n)) = Complex.I := by
      have h7 := (crd_eq (hch n).2.1 (hch n).2.2.2 hz).1
      rw [← ec, (hch n).2.2.1] at h7
      rw [← ec]; exact (pt_inj h7).symm
    have h8 := S.ord A _ (cc n).f (cc n).U hL.2.2.1 (c n).shape (c n).sparse (hch n).2.1 (hch n).2.2.2 (b n).2.2.2.2.2.2.1 (b n).2.2.2.2.2.2.2 _ hz _ hw
    rw [e3] at h8
    have hfi := (c n).fine
    have hre := (c n).res
    have h9 := S.shift K s Complex.I g ((cc n).field K g) (tcut K s Complex.I (ε n) g) I_mem hF (c n).sep (by
      show Cts (RT K (cc n).v _); rw [ec]; exact ⟨hfi.cW, hfi.cV⟩) (by show ResR _ _ (RT K (cc n).v _) _; rw [ec]; exact hre) w hw _
      (crd_eq (hch n).2.1 (hch n).2.2.2 hw).1
    have h9' : RuleR K s Complex.I (localCoord (cc n).f w) g ↔ Rule K (cc n).v w ((cc n).field K g) := h9
    rw [ec] at h9'
    exact h8.trans (h6.trans h9'.symm)
  filter_upwards [ae_all_iff.2 key, N36_2Fin.Fub.HA_mem] with w h6 hw
  have h7 : ∀ᶠ n in atTop, pt w ∈ (cc n).U := by
    have h0 : pt w ≠ pt 0 := fun e => by
      have h1 : (0 : ℝ) < w.im := hw
      rw [pt_inj e] at h1; simp at h1
    filter_upwards [(S.small s _ (RR K s Complex.I g) I_mem hF _ hT).1 {pt w}ᶜ (isOpen_compl_singleton.mem_nhds h0.symm)] with n hn
    by_contra h'
    exact hn ⟨⟨w, hw, rfl⟩, h'⟩ rfl
  obtain ⟨n, h8⟩ := h7.exists
  exact h6 n (img_eq (hch n).2.1 (hch n).2.2.2 h8)

end IGBlueprint.Lib.N48_5Fin.Rot
