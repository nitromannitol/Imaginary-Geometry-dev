import IGBlueprint.Lib.N56_2FinDefs
import IGBlueprint.Lib.N55_1FinMss
import IGBlueprint.Lib.N53_4FinOwn
import IGBlueprint.Lib.N53_4FinNea

/-!
# Node 56.2: step 1: almost every field

`run_sig`, `yp_sig`: the strip path and its projection in the logistic clock. `dataStep`: step 1, from the finished parts of the nodes 48.6, 53.4 and 55.1
which have no open input.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lt lt_strictMono)
open IGBlueprint.Lib.N48_4Fin (sig_mem sig_lt lt_sig crd)
open IGBlueprint.Lib.N55_1Fin (Bd wa wc Vs Vw Mis unpack_packed)
open IGBlueprint.Lib.N46_3Fin (lin lft)

variable {X : Curve}

theorem lft_eq (X : Curve) (τ : ℝ) : (lin X).L τ = unpack (X.run (Real.sigmoid τ)) := by
  have : Real.exp τ / (1 + Real.exp τ) = Real.sigmoid τ := by
    rw [Real.sigmoid_def, Real.exp_neg]; have := Real.exp_pos τ; field_simp; ring
  show unpack (X.run _) = _
  rw [this]

theorem run_sig (h : N46_3Fin.Ends X) (τ : ℝ) : X.run (Real.sigmoid τ) = packed ((lin X).L τ) := by
  obtain ⟨w, hw⟩ := h.inner _ (sig_mem τ)
  rw [lft_eq, hw, unpack_packed]

theorem yp_sig (h : N46_3Fin.Ends X) (τ : ℝ) : Yp X (Real.sigmoid τ) = pt ((lin X).X τ) := by
  show expPacked (X.run _) = _
  rw [run_sig h]; exact N34_5FinPrj.expPacked_pk _

theorem yp_zero (h : N46_3Fin.Ends X) : Yp X 0 = pole := by
  show expPacked (X.run 0) = _
  rw [show X.run 0 = pt 1 from h.start]
  simpa [N48_4Fin.stp_zero, N48_4Fin.estp] using N48_4Fin.estp_zero fun _ => 0

theorem yp_one (h : N46_3Fin.Ends X) : Yp X 1 = pt 0 := by
  show expPacked (X.run 1) = _
  rw [show X.run 1 = pt (-1) from h.finish]
  simpa [N48_4Fin.stp_one, N48_4Fin.estp] using N48_4Fin.estp_one fun _ => 0

/-- **Step 1.** -/
theorem dataStep : DataStep := by
  intro K p hK hp hr
  filter_upwards [N55_1Fin.sec_ae hp, N55_1Fin.viewStep K p hp, N55_1Fin.miss_ae hp hr, N53_4Fin.chordStep K p hK hp] with x G ⟨V, _⟩ M hO
  have hc : N55_1Fin.Pj K p x.rep = (lowStrip K p x.rep).map expPacked := by
    unfold N55_1Fin.Pj; rw [show conicalPath K p x.rep = lowStrip K p x.rep from ite_eq_left hK.2]
  rw [show conicalPath K p x.rep = lowStrip K p x.rep from ite_eq_left hK.2] at V
  rw [hc] at M
  have H : N48_6Fin.Sct K p x.rep := ⟨G.two.shape, G.two.str, G.shf, G.two.chd⟩
  obtain ⟨T, hT, hF⟩ := H.fam hK
  obtain ⟨φ, S, R⟩ := N48_6Fin.pathStep _ _ _ _ hF
  have h0 : shift x.rep (((0 : ℤ) : ℝ) * p.r) = x.rep := N55_1Fin.shift_zero _ _
  have hS := N48_6Fin.stg_of H hT R
  have he := hS.eq0
  have own : ∀ l ∈ T, N53_4Fin.Own (crd K p x.rep l) := fun l hl => by
    have := hO 0 l
    rw [h0] at this
    exact (this (hT l hl).1 (hT l hl).2).1
  obtain ⟨⟨ψ, hψ⟩, hE⟩ := N53_4Fin.Run'.lin_strip R
  have hco : concatenates K p x.rep (lowStrip K p x.rep) := by
    have h1 := (hS.low 0).1
    rw [h0] at h1
    exact Classical.epsilon_spec (p := concatenates K p x.rep) ⟨_, h1⟩
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, b1, b2, -⟩, -⟩ := hco
  refine ⟨V.str, he ▸ hE, he ▸ N53_4Fin.shift_valid (e := N53_4Fin.prj S) ψ hψ (fun _ => rfl) (N53_4Fin.Run'.run_valid R own), fun s hs u hu => ?_,
    fun u F hF h2 n hn => ?_, b1, b2, fun s t hs hst ht => ?_⟩
  · by_contra hn
    have h1 := V.off u hn
    unfold Vs Curve.visits at h1
    rw [encard_eq_zero] at h1
    exact eq_empty_iff_forall_notMem.1 h1 s ⟨Ioo_subset_Icc_self hs, hu⟩
  · have h1 := M u F hF h2
    rw [V.prj u F fun m hm => V.off _ fun h => hm ((hF m).2 h)] at h1
    have h3 : ∀ m ∈ F, 1 ≤ Vs (lowStrip K p x.rep) (deck m u) := fun m hm => V.on _ (N55_1Fin.wall_of_two V.str u hF h2 hm)
    refine le_antisymm (not_lt.1 fun h4 => ?_) (h3 n hn)
    have h5 : (F.card : ℕ∞) + 1 ≤ ∑ m ∈ F, Vs (lowStrip K p x.rep) (deck m u) := by
      rw [← Finset.add_sum_erase F _ hn]
      have h6 : ((F.erase n).card : ℕ∞) ≤ ∑ m ∈ F.erase n, Vs (lowStrip K p x.rep) (deck m u) := by
        calc ((F.erase n).card : ℕ∞) = ∑ m ∈ F.erase n, (1 : ℕ∞) := by simp
          _ ≤ _ := Finset.sum_le_sum fun m hm => h3 m (Finset.mem_of_mem_erase hm)
      have h7 : (2 : ℕ∞) ≤ Vs (lowStrip K p x.rep) (deck n u) := N55_1Fin.two_le_iff.1 h4
      have h8 : (F.card : ℕ∞) = ((F.erase n).card : ℕ∞) + 1 := by exact_mod_cast (Finset.card_erase_add_one hn).symm
      rw [h8, add_assoc, add_comm]
      exact add_le_add (by norm_num; exact h7) h6
    have h6 := h5.trans h1
    have : F.card + 1 ≤ F.card := by exact_mod_cast h6
    omega
  · obtain ⟨s', h1, h2⟩ := exists_between hst
    obtain ⟨t', h3, h4⟩ := exists_between h2
    have hs' : s' ∈ Ioo (0:ℝ) 1 := ⟨hs.trans_lt h1, h2.trans_le ht⟩
    have ht' : t' ∈ Ioo (0:ℝ) 1 := ⟨hs'.1.trans h3, h4.trans_le ht⟩
    have h5 : ψ.symm (lt s') < ψ.symm (lt t') := ψ.symm.strictMono (lt_strictMono hs' ht' h3)
    obtain ⟨r, hr, h6, -⟩ := N53_4Fin.Run'.grow R own le_rfl h5
    have h7 : lt s' < ψ r := (ψ.symm_apply_lt).1 hr.1
    have h8 : ψ r < lt t' := (ψ.lt_symm_apply).1 hr.2
    refine ⟨Real.sigmoid (ψ r), ⟨h1.trans ?_, lt_trans ?_ h4⟩, S r, ?_, h6⟩
    · rw [← sig_lt hs']; exact Real.sigmoid_lt h7
    · rw [← sig_lt ht']; exact Real.sigmoid_lt h8
    · rw [he, run_sig hE, hψ]

end IGBlueprint.Lib.N56_2Fin
