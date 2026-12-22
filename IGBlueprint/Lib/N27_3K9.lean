import IGBlueprint.Lib.N27_3K9Sel
import IGBlueprint.Lib.N27_3K9Rec
import IGBlueprint.Lib.N27_3K9Conf
import IGBlueprint.Lib.N28_4FinTrial
import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N28_2FinFine

/-!
# Node 27.3, piece K9: short helpers with the same angle

`short_helpers`: the first clause of 27.3 from the second clause of 27.1 (`ShrinkingTrials`), the rule at
first contacts and persistence. The receiver is stopped at a rational time `T₀` a little after the end of
its fresh arc. A rational base point near the arc has its closest point on the stopped receiver inside the
arc; the helpers start in the disc between them (`N28_4FinSel`), so they are chosen by the record. The first
contact of a short trial has gap 0, hence it is a merger, and persistence prolongs it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K9

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N28_2Fin (IsPath Fine low_alive ae_fine localArc_cont localArc_small LocArc)
open IGBlueprint.Lib.N28_4Fin (Based Iso pass ds ft sel qs qs_dense measurable_ft measurable_sel)

/-- A dense list contains a dense list without repetitions. -/
theorem exists_labels {U : Window} {z : ℕ → ℂ} (hz : denseList U fun i => z (i + 1))
    (h0 : (points U).Nonempty) : ∃ (l : ℕ → ℕ) (c : ℕ → ℂ), (∀ j, l j ≠ 0) ∧ (∀ j, 1 ≤ j → z (l j) = c j) ∧
      (Function.Injective fun m => c (m + 1)) ∧
      ∀ O : Set ℂ, IsOpen O → O ⊆ points U → O.Nonempty → ∃ m, c (m + 1) ∈ O := by
  classical
  let S : Set ℂ := range fun i => z (i + 1)
  have hhit : ∀ O : Set ℂ, IsOpen O → O ⊆ points U → O.Nonempty → (O ∩ S).Nonempty := by
    rintro O hO hOU ⟨w, hw⟩
    exact mem_closure_iff.1 (hz.2 (hOU hw)) O hO hw
  have hinf : S.Infinite := by
    intro hfin
    obtain ⟨w, hw⟩ := h0
    have h1 : (points U \ S).Nonempty :=
      ((infinite_of_mem_nhds w (U.isOpen.mem_nhds hw)).sdiff hfin).nonempty
    obtain ⟨y, hy, hy'⟩ := hhit _ (U.isOpen.sdiff hfin.isClosed) sdiff_subset h1
    exact hy.2 hy'
  have : Infinite S := hinf.to_subtype
  have : Countable S := (countable_range _).to_subtype
  obtain ⟨hden⟩ := nonempty_denumerable S
  let E : ℕ ≃ S := (Denumerable.eqv S).symm
  choose i hi using fun s : S => s.2
  refine ⟨fun j => i (E (j - 1)) + 1, fun j => (E (j - 1) : ℂ), fun j => Nat.succ_ne_zero _,
    fun j _ => hi _, fun m n h => ?_, fun O hO hOU hne => ?_⟩
  · simp only [Nat.add_sub_cancel] at h
    exact E.injective (Subtype.ext h)
  · obtain ⟨w, hw, hwS⟩ := hhit O hO hOU hne
    refine ⟨E.symm ⟨w, hwS⟩, ?_⟩
    simp only [Nat.add_sub_cancel, Equiv.apply_symm_apply]
    exact hw

section Path

variable {a : Passage} {y : ℝ → ℂ} {T s : ℝ} (hI : Iic T ⊆ a.I) (hy : ∀ t ≤ T, y t = a.pos t) (hs : s < T)
include hy hs

theorem locArc_stopped (h : a.localArc s) : LocArc y s := by
  obtain ⟨d₀, hd₀, h1⟩ := localArc_small h
  have hd : 0 < min d₀ (T - s) := lt_min hd₀ (by linarith)
  obtain ⟨-, hc, hi, -⟩ := h1 _ hd (min_le_left _ _)
  have he : EqOn y a.pos (Icc (s - min d₀ (T - s)) (s + min d₀ (T - s))) := fun t ht =>
    hy t (by linarith [ht.2, min_le_right d₀ (T - s)])
  exact ⟨_, hd, hc.congr he, hi.congr he.symm⟩

theorem straight_stopped {f : Flattening} (h : f.straight a s) : f.straight (pass y) s := by
  obtain ⟨h1, h2, N, hN, h3, h4⟩ := h
  have he : ∀ t ∈ N ∩ Iic T, (pass y).pos t = a.pos t := fun t ht => hy t ht.2
  refine ⟨h1, ?_, N ∩ Iic T, inter_mem hN (Iic_mem_nhds hs), fun p hp q hq hpq => ?_, fun t ht => ?_⟩
  · rw [show (pass y).pos s = a.pos s from hy s hs.le]; exact h2
  · dsimp only; rw [he p hp, he q hq]; exact h3 hp.1 hq.1 hpq
  · rw [he t ht]; exact h4 t ht.1

include hI

theorem iso_iff : Iso y T s ↔ ∀ N ∈ 𝓝 s, a.pos s ∉ closure (a.pos '' ((a.I ∩ Iic T) \ N)) := by
  have h1 : a.I ∩ Iic T = Iic T := inter_eq_right.2 hI
  have h2 : ∀ N : Set ℝ, y '' (Iic T \ N) = a.pos '' (Iic T \ N) := fun N =>
    image_congr fun t ht => hy t ht.1
  unfold Iso
  rw [h1, hy s hs.le]
  simp only [h2]

end Path

theorem short_helpers {k : ℝ} (hk : flowing k) (hS : ShrinkingTrials k) (h1 : ∀ b, FirstRule k b)
    (h2 : ∀ b, Persist k b) : ShortHelpers k := by
  intro Ω _ b P z θ h γ hF hd
  have hz0 : z 0 ∈ points b.U := (hF.2.2.2.2.1 0).1
  obtain ⟨l, c, hl0, hlc, hcinj, hcd⟩ := exists_labels hd ⟨_, hz0⟩
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around b.U (z i)) (γ x i) := ae_all_iff.2 fun i =>
    ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hF.1)
      (show (Seed.flow k 0 0).q < 4 from hF.1.2) hF.2.1 (hF.2.2.2.2.1 i)
  -- the rule and persistence for the pairs (receiver, helper)
  have hpair : ∀ᵐ x ∂P, ∀ i, i ≠ 0 →
      (∀ T s t, (Passage.ray b.U (z 0) (γ x 0) k θ).firstAt (Passage.ray b.U (z i) (γ x i) k θ) T s t →
        (Passage.ray b.U (z 0) (γ x 0) k θ).rule (Passage.ray b.U (z i) (γ x i) k θ) k s t) ∧
      ∀ s t, (Passage.ray b.U (z 0) (γ x 0) k θ).freshAt (Passage.ray b.U (z i) (γ x i) k θ) s t →
        (Passage.ray b.U (z 0) (γ x 0) k θ).matchedIn (Passage.ray b.U (z i) (γ x i) k θ) k s t →
          (Passage.ray b.U (z 0) (γ x 0) k θ).matchedOut (Passage.ray b.U (z i) (γ x i) k θ) k s t := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : i = 0
    · exact ae_of_all _ fun _ h => absurd hi h
    have hp := N27_5Fin.ordinary_precomp hF (![0, i]) (by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
    filter_upwards [h1 b P _ _ h _ hp, h2 b P _ _ h _ hp] with x hx hx' _
    exact ⟨hx, hx'⟩
  -- all choices of a rational time, a level, a base point and a side
  have : Countable Side := ⟨fun e => if e = .left then 0 else 1, fun e e' => by
    cases e <;> cases e' <;> simp⟩
  have key : ∀ᵐ x ∂P, ∀ (T₀ : ℚ) (n₀ m : ℕ) (e : Side), _ := ae_all_iff.2 fun T₀ => ae_all_iff.2 fun n₀ =>
    ae_all_iff.2 fun m => ae_all_iff.2 fun e =>
      trials_of (n₀ := n₀) hS hF (T₀ : ℝ) (measurable_ft (qs m) T₀)
        (g := fun y n => l (sel (qs m) T₀ c y n))
        (measurable_pi_iff.2 fun n => (measurable_of_countable l).comp (measurable_sel _ _ c n)) e
  filter_upwards [hfine, hpair, key] with x hf hR hK
  intro a r u v hru huv hfr O hO
  have pa : IsPath (a 0) := (hf 0).isPath
  -- the stopped receiver
  obtain ⟨w, hw, hwf⟩ := fresh_beyond pa hfr
  obtain ⟨T₀, hT1, hT2⟩ := exists_rat_btwn hw
  have hfT := hwf T₀ ⟨hT1, hT2⟩
  have hTI : (T₀ : ℝ) ∈ (a 0).I := hfT.2.1 ⟨hfT.1.le, le_rfl⟩
  have hI : Iic (T₀ : ℝ) ⊆ (a 0).I := low_alive hTI
  obtain ⟨n₀, hn₀⟩ := id hTI
  set y : ℝ → ℂ := fun t => (γ x 0 n₀).η (min T₀ t) + z 0 with hydef
  have hy : ∀ t ≤ (T₀ : ℝ), y t = (a 0).pos t := fun t ht => by
    have e1 : (a 0).pos t = _ := (hf 0).pos_eq (p := .flow k 0 0) (θ := θ) (j := 0) (hI ht)
    rw [e1, ((hf 0).walks.read (ht.trans hn₀)).2, hydef]
    simp only [min_eq_right ht]
  have hpast : Past y (z 0) := by
    refine ⟨(((hf 0).walks.continuous_η n₀).comp (by fun_prop)).add continuous_const, ?_⟩
    have h3 : Tendsto (fun t => (γ x 0 n₀).η t + z 0) atBot (𝓝 (z 0)) := by
      simpa using ((hf 0).walks.geo n₀).1.add_const (z 0)
    refine h3.congr' ?_
    filter_upwards [Iic_mem_atBot (T₀ : ℝ)] with t ht
    simp only [hydef, min_eq_right (show t ≤ T₀ from ht)]
  -- an interior point of the arc
  have hrI : r ∈ (a 0).I := hfr.2.1 ⟨le_rfl, hfr.1.le⟩
  obtain ⟨ε₁, hε₁, hε₁O⟩ := Metric.mem_nhds_iff.1 ((localArc_cont (pa.arc r hrI)).preimage_mem_nhds
    (interior_mem_nhds.2 hO))
  obtain ⟨u', hu', hu'u, hu'ε⟩ : ∃ u' > r, u' ≤ u ∧ u' ≤ r + ε₁ :=
    ⟨min u (r + ε₁), lt_min hru (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hin : ∀ t ∈ Ioo r u', (a 0).pos t ∈ interior O := fun t ht => hε₁O (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  set s₀ := (r + u') / 2 with hs₀
  have hs₀T : s₀ < T₀ := by linarith
  have isoT : ∀ t, r < t → t < T₀ → Iso y T₀ t := fun t h3 h4 =>
    (iso_iff hI hy h4).2 (N27_5Fin.isolated_of_fresh pa hfT ⟨h3.le, h4.le⟩).2.2
  obtain ⟨m, hb, hsm⟩ := exists_base hpast (locArc_stopped hy hs₀T (pa.arc s₀ (hI hs₀T.le))) qs_dense hs₀T
    (isoT s₀ (by linarith) hs₀T) (show 0 < (u' - r) / 2 by linarith)
  set s := ft (qs m) T₀ y with hs
  have hsr : s ∈ Ioo r u' := ⟨by linarith [hsm.1], by linarith [hsm.2]⟩
  have hsT : s < T₀ := hb.lt
  have hsI : s ∈ (a 0).I := hI hsT.le
  have hys : y s = (a 0).pos s := hy s hsT.le
  have hnear : Near (fun j => c (j + 1)) (y (ft (qs m) T₀ y)) := by
    have h3 : (a 0).pos s ∈ points b.U := by
      have h4 := (hf 0).walks.pos_mem hsI
      have e1 : (a 0).pos s = _ := (hf 0).pos_eq (p := .flow k 0 0) (θ := θ) (j := 0) hsI
      rw [e1]; exact (N28_2Fin.points_around' b.U (z 0)).1 h4
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 b.U.isOpen _ h3
    refine ⟨ρ, hρ, fun O' hO' hsub hne => hcd O' hO' (hsub.trans ?_) hne⟩
    rw [← hs, hys]; exact hρU
  have hcand := sel_cand (c := c) hpast hnear (fun _ => rfl) hb
  have hge : ∀ n, 1 ≤ sel (qs m) T₀ c y n := fun n => (hcand n).1.1
  have hzc : ∀ n, z (l (sel (qs m) T₀ c y n)) = c (sel (qs m) T₀ c y n) := fun n => hlc _ (hge n)
  obtain ⟨f, hfs⟩ := N27_3Fin.exists_straight (pa.arc s hsI)
  obtain ⟨e, he⟩ := one_side (c := c) hpast hnear (fun _ => rfl) hb (straight_stopped hy hsT hfs)
  -- the trials in a small neighborhood
  set C := closure ((a 0).pos '' (((a 0).I ∩ Iic (T₀ : ℝ)) \ Ioo r u')) with hC
  have hz0C : z 0 ∈ C := by
    refine mem_closure_of_tendsto hpast.bot ?_
    filter_upwards [eventually_le_atBot (min r T₀)] with t ht
    have ht1 := ht.trans (min_le_left _ _)
    have ht2 := ht.trans (min_le_right _ _)
    exact ⟨t, ⟨⟨hI ht2, ht2⟩, fun h => absurd h.1 (not_lt.2 ht1)⟩, (hy t ht2).symm⟩
  have hO' : interior O ∩ Cᶜ ∈ 𝓝 ((a 0).pos s) :=
    inter_mem (isOpen_interior.mem_nhds (hin s hsr)) (isClosed_closure.isOpen_compl.mem_nhds
      ((N27_5Fin.isolated_of_fresh pa hfT ⟨hsr.1.le, hsT.le⟩).2.2 _ (Ioo_mem_nhds hsr.1 hsr.2)))
  have hne : (a 0).pos s ≠ z 0 := by rw [← hys]; exact hb.ne
  have hinj : Function.Injective (z ∘ fun n => l (sel (qs m) T₀ c y n)) := fun p q hpq => by
    have h3 : c (sel (qs m) T₀ c y p) = c (sel (qs m) T₀ c y q) := by
      rw [← hzc, ← hzc]; exact hpq
    obtain ⟨p', hp'⟩ := Nat.exists_eq_add_of_le' (hge p)
    obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le' (hge q)
    rw [hp', hq'] at h3
    have h4 : p' = q' := hcinj h3
    exact (sel_strictMono (c := c) hpast hnear (fun _ => rfl) hb).injective (by rw [hp', hq', h4])
  have happ : (a 0).approaching s e (z ∘ fun n => l (sel (qs m) T₀ c y n)) := by
    have e1 : (z ∘ fun n => l (sel (qs m) T₀ c y n)) = c ∘ sel (qs m) T₀ c y := funext hzc
    rw [e1]
    refine ⟨?_, f, hfs, he⟩
    rw [← hys]; exact sel_tendsto (c := c) hpast hnear (fun _ => rfl) hb
  obtain ⟨n, s', t, hfirst, hsub, hsg, -⟩ := (hK T₀ n₀ m e hn₀ hsT
    (N27_5Fin.isolated_of_fresh pa hfT ⟨hsr.1.le, hsT.le⟩) hne hinj (fun n => hl0 _) happ _ hO').exists
  set i := l (sel (qs m) T₀ c y n) with hi
  have hi0 : i ≠ 0 := hl0 _
  have hs'I : s' ∈ (a 0).I ∩ Iic (T₀ : ℝ) := hfirst.2.2.1.2.1
  have hs' : s' ∈ Ioo r u' := by
    by_contra hcon
    have h3 : (a 0).pos s' ∈ (a i).earlier t := by
      rw [hfirst.2.2.2.2.1]
      exact subset_closure ⟨t, ⟨N27_5Fin.fresh_mem hfirst.2.2.2.1, mem_Iic.2 le_rfl⟩, rfl⟩
    exact (hsub h3).2 (subset_closure ⟨s', ⟨hs'I, hcon⟩, rfl⟩)
  have hrule := (hR i hi0).1 T₀ s' t hfirst
  have hout := (hrule.2.1 e 0 hsg).2.2.2.1.1 (mul_zero _)
  refine ⟨i, hi0, confined_of_contact (hf 0) (hf i) hfr ⟨hs'.1, hs'.2.trans_le hu'u⟩ huv hT1.le hfirst
    (hsub.trans fun p hp => interior_subset hp.1) (fun h3 => (hsub h3).2 hz0C) (fun t _ ht heq => ?_) hout
    (hR i hi0).2⟩
  have h3 := (hcand n).1.2.1
  rw [← hzc n, ← hi] at h3
  have h4 := hb.le t ht
  rw [hy t ht] at h4
  exact absurd h3 (not_lt.2 (h4.trans_eq (by rw [← heq])))

end IGBlueprint.Lib.N27_3K9
