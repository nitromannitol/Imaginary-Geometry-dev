import IGBlueprint.Lib.N40_3FinPerTrn

/-!
# Node 40.3: persistence from the strands of the past

`stick_fl`: where a path is a strand, it does not leave a fresh ordinary ray. `Known`: what is known about one sample of a run
after its last change. `stick_of`: from this, and if the run is a strand of some angle at every earlier time which is not a
change, the run leaves no fresh ordinary ray. Deterministic; induction over intervals of a fixed length, since a contact is with
a place which was visited at least this long ago.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N40_3Per
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N40_3Fin hiding sd Rd
open IGBlueprint.Lib.N28_1Fin (GoodPlane)
open IGBlueprint.Lib.N29_1 (ProperLine)


variable {p : Seed} {w : ℂ} {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {φ : ℝ}

/-- **A strand does not leave a fresh ordinary ray.** -/
theorem stick_fl {h : PlaneField} {u : ℝ → ℂ} {t : ℝ} (H : Fl (U := ⊤) hk hG F φ w p h u t) : Stick hk hG F φ w h u t := by
  intro L g j s s' hL hg hf hx hlog _ _ _ he hco
  obtain ⟨i, v, v', -, -, hgm, -⟩ := H.chart hL hg hf hx hlog one_pos
  have h1 := hg.cr (i + 1) (j + 1) v s (show ln F φ (rs i) g v = ln F φ (rs j) g s by rw [hgm.pos, he])
  exact hgm.co.trans (h1.keep (hgm.co_neg.symm.trans hco))

/-- What is known about a run after its last change `a`. -/
structure Known (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (𝒩 : Set Nest) (A : ℕ → ℝ) (h : PlaneField) (e : PlaneRay) (l : List (ℝ × ℝ)) (a : ℝ) : Prop where
  pools : Pools hk hG 𝒩 A h
  charts : ∀ i, Charts hk hG F (A i) w h
  plane : GoodPlane e
  line : ProperLine e.tipLog
  exp : ∀ t, Complex.exp (e.tipLog t) = e.η t
  range : ∀ t, e.X t ∈ Icc 0 (2 * π)
  last : ∀ i ∈ l, i.2 ≤ a
  self : ∀ s > a, ∀ (z : ℂ), Complex.exp z = e.η s → ∀ B ∈ 𝓝 (e.η s), ∀ a : Passage, Whole e a →
    ∃ L : Lab, L.ok ⊤ ∧ e.η s ∈ points L.win ∧ L.sh.log (e.η s) = z ∧ points L.win ⊆ B ∧
      SelfNear 𝒩 p.q (L.sh.field L.win p h) a s
  noret : ∀ s > a, (∀ (m : ℚ) T, FirstRep e m T → T < s → e.η s ≠ e.η T) ∧ ∀ i ∈ l, e.η s ≠ e.η i.2
  new : ∀ s > a, e.X s ∈ Ioo 0 (2 * π) → Fl (U := ⊤) hk hG F φ w p h e.tipLog s
  free : ∀ r ≥ a, ∀ ε > 0, ∃ q : ℝ, r < q ∧ q < r + ε ∧ e.X q ∈ Ioo 0 (2 * π)
  start : ∀ ε > 0, ∃ t' ∈ Ioo a (a + ε), Fl (U := ⊤) hk hG F φ w p h e.tipLog t'

variable {𝒩 : Set Nest} {A : ℕ → ℝ} {h : PlaneField} {e : PlaneRay} {l : List (ℝ × ℝ)} {a : ℝ}

/-- **Persistence from the strands of the past.** -/
theorem stick_of (h𝒩 : ∀ N ∈ 𝒩, N.valid) (hN : NestLand 𝒩) (H : Known hk hG F φ w 𝒩 A h e l a) {S : Set ℝ} (hφ : φ ∈ S)
    (hA : ∀ ψ ∈ S, ∀ n : ℤ, ∃ i, A i = trn p ψ n)
    (hold : ∀ y < a, (∀ i ∈ l, i.2 ≠ y) → ∃ ψ ∈ S, Fl (U := ⊤) hk hG F ψ w p h e.tipLog y) (hla : ∃ i ∈ l, i.2 = a) :
    ∀ s > a, Stick hk hG F φ w h e.tipLog s := by
  intro T hT
  obtain ⟨i₀, hi₀⟩ := hA φ hφ 0
  have hi₀ : A i₀ = φ := by rw [hi₀]; simp [trn]
  have hch : Charts hk hG F φ w h := hi₀ ▸ H.charts i₀
  obtain ⟨m, hm, hmi, hme⟩ := H.plane.lift
  obtain ⟨δ, hδ, hsep⟩ := N28_1Fin.repeat_sep (m := a - 1) (t := T) hm.continuousOn hmi.injOn fun x _ => hme x
  have key : ∀ n : ℕ, ∀ s ∈ Ioo a (a + n * min δ 1), s ≤ T → Stick hk hG F φ w h e.tipLog s := by
    intro n
    induction n with
    | zero => intro s hs; simp at hs
    | succ n ih =>
      intro s hs hsT
      have hd0 : 0 < min δ 1 := lt_min hδ one_pos
      by_cases hX : e.X s ∈ Ioo 0 (2 * π)
      · exact stick_fl (H.new s hs.1 hX)
      have hz : N28_2P10.Zero e s := by
        have h1 := H.range s
        by_contra h2
        unfold N28_2P10.Zero at h2; push Not at h2
        exact hX ⟨h1.1.lt_of_ne (Ne.symm h2.1), h1.2.lt_of_ne h2.2⟩
      have ho : ∃ y < s, e.η y = e.η s := old_of_zero H.plane hz fun r hr => by
        obtain ⟨q, q1, q2, q3⟩ := H.free (max r a) (le_max_right _ _) (s - max r a) (sub_pos.2 (max_lt hr hs.1))
        exact ⟨q, ⟨(le_max_left _ _).trans_lt q1, by linarith⟩, q3⟩
      have hW := whole_ownP H.line H.exp 0
      obtain ⟨u, t, S', y, hC⟩ := contact_of_old hW H.plane (H.noret s hs.1).1 ho
      have hys : y < s := hC.old.2.trans_le hC.mem.1
      have hye : e.η s = e.η y := by have := hC.eq; rwa [hW.pos] at this
      have hyc : ∀ i ∈ l, i.2 ≠ y := fun i hi h1 => (H.noret s hs.1).2 i hi (by rw [h1, hye])
      obtain ⟨ψ, hψ, hfl⟩ : ∃ ψ ∈ S, Fl (U := ⊤) hk hG F ψ w p h e.tipLog y := by
        rcases lt_trichotomy y a with h1 | h1 | h1
        · exact hold y h1 hyc
        · obtain ⟨i, hi, hia⟩ := hla
          exact absurd (hia.trans h1.symm) (hyc i hi)
        · have h2 := hsep y s (by linarith) hys hsT hye.symm
          have h3 := min_le_left δ 1
          have h4 := hs.2
          push_cast at h4
          refine ⟨φ, hφ, strand_upto (b := min (a + n * min δ 1) s) hch (fun r _ => H.line.cont.continuousAt) (fun r hr => ?_) H.start h1
            (lt_min (by linarith) hys)⟩
          exact ih r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ ((hr.2.le.trans (min_le_right _ _)).trans hsT)
      obtain ⟨n', hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (e.tipLog s) = Complex.exp (e.tipLog y) by
        rw [H.exp, H.exp, hye])
      have hc1 : e.tipLog y + fullTurn * n' * Complex.I = e.tipLog s := by rw [hn']; unfold fullTurn; push_cast; ring
      have hc2 : ∀ r, Complex.exp (e.tipLog r + fullTurn * n' * Complex.I) = e.η r := fun r => by
        rw [← H.exp]
        exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n', by unfold fullTurn; push_cast; ring⟩
      obtain ⟨b, hb⟩ := hA ψ hψ n'
      have hfl' := fl_turn hfl n'
      rw [← hb] at hfl'
      have h5 := stick_contact (s := s) h𝒩 hN H.pools H.charts H.plane H.line H.exp (H.self s hs.1 _ (H.exp s)) ⟨u, t, S', hC⟩
        hc1 hc2 hfl' i₀
      rwa [hi₀] at h5
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - a) / min δ 1)
  exact key n T ⟨hT, by rw [div_lt_iff₀ (lt_min hδ one_pos)] at hn; linarith⟩ le_rfl

end IGBlueprint.Lib.N40_3Per
