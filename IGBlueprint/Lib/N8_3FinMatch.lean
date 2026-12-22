import IGBlueprint.Lib.N8_3FinBack
import IGBlueprint.Lib.N8_3FinAgree
import IGBlueprint.Lib.N8_3FinEnd
import IGBlueprint.Lib.N8_3FinEvt
import IGBlueprint.Lib.N8_3FinSub

/-!
# Node 8.3: one pair of paths with a common part

`common_part`: the deterministic step. If the path of `a` survives, stays outside the ball of radius
`R` after `s`, has large gaps at `t`, and the restarted path of `b` does not come close to the images
of `0`, then the common part up to `t` is followed by parts outside the ball, and a finite end point
of `b` lies in `(-∞, -L]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.N6_3
open InteractingSLE.Theorem14.SB.Vq (IsBadPoint)

/-- The word with the last left mark and marks at the origin. -/
def lw (u : Word) (L : ℝ) : Word := seeded (u.lastLeft L)

def i₀ (u : Word) (L : ℝ) : Fin (lw u L).left.length := ⟨0, Nat.succ_pos _⟩
def j₀ (u : Word) (L : ℝ) : Fin (lw u L).right.length := ⟨0, Nat.succ_pos _⟩
def iL (u : Word) (L : ℝ) : Fin (lw u L).left.length :=
  ⟨u.left.length + 1, by simp [lw, seeded, Word.lastLeft]⟩

theorem lw_i₀ (u : Word) (L : ℝ) : (lw u L).xL (i₀ u L) = 0 := rfl
theorem lw_j₀ (u : Word) (L : ℝ) : (lw u L).xR (j₀ u L) = 0 := rfl

theorem lw_get (u : Word) (L : ℝ) :
    (lw u L).left.get (iL u L) = (-L, -2 - u.total .left) := by
  show ((0, 0) :: (u.left ++ [(-L, -2 - u.total .left)]))[u.left.length + 1] = _
  simp

theorem lw_left {u : Word} {L : ℝ} {i : Fin (lw u L).left.length} (hi : i ≠ iL u L) :
    (lw u L).left.get i ∈ (0, 0) :: u.left := by
  obtain ⟨i, h⟩ := i
  have h1 : (lw u L).left.length = u.left.length + 2 := by simp [lw, seeded, Word.lastLeft]
  have h2 : i ≠ u.left.length + 1 := fun h => hi (Fin.ext h)
  have h3 : i < ((0, 0) :: u.left).length := by
    rw [List.length_cons]; omega
  have h4 : (lw u L).left.get ⟨i, h⟩ = ((0, 0) :: u.left)[i] := by
    show (((0, 0) :: u.left) ++ [(-L, -2 - u.total .left)])[i] = _
    exact List.getElem_append_left h3
  rw [h4]
  exact List.getElem_mem h3

/-- The gaps are read by the force values of the marks at the origin. -/
theorem gap_of {w : Word} {a : Stage} (ha : N7_3Fin.Facts (seeded w) a) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) : a.V .right 0 t - a.W t = gapR a.realDriver t ∧
      a.W t - a.V .left 0 t = gapL a.realDriver t := by
  have h1 := N42_1Fin.right_img ha.frozen.1 ha.zero ha.trans ht
    (⟨0, Nat.succ_pos _⟩ : Fin (seeded w).right.length)
  have h2 := N42_1Fin.left_img ha.frozen.1 ha.trans ht
    (⟨0, Nat.succ_pos _⟩ : Fin (seeded w).left.length)
  have e : a.realDriver t = a.W t := congrArg a.W (Real.toNNReal_coe)
  have h1' : a.V .right 0 t = rightImg a.realDriver 0 t := h1
  have h2' : a.V .left 0 t = -rightImg (fun s => -a.realDriver s) (-0) t := h2
  rw [neg_zero] at h2'
  rw [gapR, gapL, e, h1', h2']
  exact ⟨rfl, by ring⟩

theorem common_part {w u : Word} {a b : Stage} {L : ℝ} (ha : N7_3Fin.Facts (seeded w) a)
    (hb : N7_3Fin.Facts (lw u L) b) (hu : u.ordered) (hal : a.life = ⊤) {s t : ℝ≥0} (hst : s ≤ t)
    {ρ R N M K Δ : ℝ} (hcut : cut ρ a.path = cut ρ b.path) (hR0 : 0 < R)
    (hN : a ∉ Big N s) (hM : a ∉ Big M t) (hMρ : M < ρ) (hB : a ∉ Back R s)
    (hK : a.toDrive ∉ Tight K t) (hmk : ∀ e, ∀ m ∈ u.atSide e, |m.1| < R)
    (hΔ : 4 * R + (24 * N + 8 * √s) + N < Δ) (hRL : R ≤ L) (hML : 3 * M ≤ L)
    (hret : ¬ ((t : ℝ≥0∞) < b.life ∧
      StageMarkov.stSt (lw u L) t b ∈ SG K R (i₀ u L) (iL u L) (j₀ u L) ∧
      StageMarkov.rpath (lw u L) t b ∈ Hit ((StageMarkov.stSt (lw u L) t b).2 (j₀ u L)) Δ ∪
        Hit ((StageMarkov.stSt (lw u L) t b).1 (i₀ u L)) Δ))
    (hre : (t : ℝ≥0∞) < b.life → N15_1.RestartTraceAt (lw u L) t b)
    (hfin : b.path.finish ≠ pole → ∃ z : ℂ, b.path.finish = pt z ∧
      IsBadPoint (u.lastLeft L).xL (u.lastLeft L).xR (u.lastLeft L).ρL (u.lastLeft L).ρR z)
    (htot : ∀ e, -2 < u.total e) :
    (t : ℝ≥0∞) < b.life ∧ (∀ r ≤ t, a.η r = b.η r ∧ a.W r = b.W r) ∧
      (∀ r, t ≤ r → R ≤ ‖a.η r‖ ∧ R ≤ ‖b.η r‖) ∧
      (b.life < ⊤ → ∃ x : ℝ, x ≤ -L ∧ b.endPoint = realPt x) := by
  have hL0 : 0 < L := hR0.trans_le hRL
  have hca := cont_of ha
  have hcb := cont_of hb
  obtain ⟨hN1, -, hN3, hN4⟩ := not_big hca hN
  obtain ⟨hM1, hM2, hM3, hM4⟩ := not_big hca hM
  have hlt : ∀ r : ℝ≥0, (r : ℝ≥0∞) < a.life := fun r => by rw [hal]; exact ENNReal.coe_lt_top
  rw [(gap_of ha (hlt s)).1] at hN3
  rw [(gap_of ha (hlt s)).2] at hN4
  rw [(gap_of ha (hlt t)).1] at hM3
  rw [(gap_of ha (hlt t)).2] at hM4
  have hBa := not_back hca hal hB
  obtain ⟨htl, hab⟩ := agree_of_cut ha.gen hal ha.frozen.1 ha.zero hb.gen hb.frozen.1 hb.zero hcut
    (T := t) fun r hr => (hM2 r hr).trans_lt hMρ
  have hKR : K ≤ gapR a.realDriver t ∧ K ≤ gapL a.realDriver t := by
    by_contra h
    rw [not_and_or, not_le, not_le] at h
    exact hK ⟨hal, hca.2, h⟩
  have hac : Continuous a.realDriver := ha.frozen.1.comp continuous_real_toNNReal
  have hbc : Continuous b.realDriver := hb.frozen.1.comp continuous_real_toNNReal
  have hb0' : b.realDriver 0 = 0 := by simpa [Drive.realDriver] using hb.zero
  have hWW : ∀ r ∈ Icc (0 : ℝ) t, b.realDriver r = a.realDriver r := fun r hr =>
    (hab r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)).2.symm
  have hWt : b.W t = a.W t := (hab t le_rfl).2.symm
  have ea : a.realDriver t = a.W t := congrArg a.W (Real.toNNReal_coe)
  have hIR : ∀ x, rightImg b.realDriver x t = rightImg a.realDriver x t := fun x =>
    InteractingSLE.Sec7.Lemma71B.rightImg_congr hac t.2 hWW x
  have hIL : ∀ x, rightImg (fun r => -b.realDriver r) x t = rightImg (fun r => -a.realDriver r) x t :=
    fun x => InteractingSLE.Sec7.Lemma71B.rightImg_congr hac.neg t.2
      (fun r hr => congrArg Neg.neg (hWW r hr)) x
  have hbn : Continuous fun r => -b.realDriver r := hbc.neg
  have hbn0 : (fun r => -b.realDriver r) 0 = 0 := by simp [hb0']
  have hs2 : ∀ j, (StageMarkov.stSt (lw u L) t b).2 j =
      rightImg b.realDriver ((lw u L).xR j) t - b.W t :=
    pos_right hb.frozen.1 hb.zero hb.trans htl
  have hs1 : ∀ i, (StageMarkov.stSt (lw u L) t b).1 i =
      -rightImg (fun r => -b.realDriver r) (-(lw u L).xL i) t - b.W t :=
    pos_left hb.frozen.1 hb.trans htl
  have hs2' : (StageMarkov.stSt (lw u L) t b).2 (j₀ u L) = gapR a.realDriver t := by
    rw [hs2, lw_j₀, hIR, hWt, gapR, ea]
  have hs1' : (StageMarkov.stSt (lw u L) t b).1 (i₀ u L) = -gapL a.realDriver t := by
    rw [hs1, lw_i₀, neg_zero, hIL, hWt, gapL, ea]
    ring
  have ho : (lw u L).ordered := ordered_more (ordered_last hu hL0 fun m hm =>
    (hmk .left m hm).trans_le hRL)
  have hSG : StageMarkov.stSt (lw u L) t b ∈ SG K R (i₀ u L) (iL u L) (j₀ u L) := by
    refine ⟨?_, ?_, ?_, fun j => ?_, fun i hi => ?_⟩
    · rw [hs1', neg_neg]; exact hKR.2
    · rw [hs2']; exact hKR.1
    · have h1 : (StageMarkov.stSt (lw u L) t b).1 (iL u L) =
          N6_1.limg b.realDriver (-L) t - b.W t := by
        rw [hs1]
        have : (lw u L).xL (iL u L) = -L := congrArg Prod.fst (lw_get u L)
        rw [this]; rfl
      have h2 := limg_le hb.frozen.1 hb.zero hL0.le t.coe_nonneg
      have h3 := (abs_le.1 (hM1 t le_rfl)).1
      rw [hs1', h1, neg_neg, hWt]
      linarith
    · have h1 : (lw u L).xR j ≤ R := by
        have h2 : (lw u L).right.get j ∈ (0, 0) :: u.right := List.get_mem _ _
        rcases List.mem_cons.1 h2 with h3 | h3
        · rw [show (lw u L).xR j = 0 from congrArg Prod.fst h3]; exact hR0.le
        · exact (le_abs_self _).trans (hmk .right _ h3).le
      have h2 := (img_near (t := t) hbc hb0' (ho.2.2.2 j) t.coe_nonneg).2
      rw [hs2, hs2, lw_j₀]
      linarith
    · have h1 : -(lw u L).xL i ≤ R := by
        rcases List.mem_cons.1 (lw_left hi) with h3 | h3
        · rw [show (lw u L).xL i = 0 from congrArg Prod.fst h3, neg_zero]; exact hR0.le
        · exact (neg_le_abs _).trans (hmk .left _ h3).le
      have h2 := (img_near (t := t) hbn hbn0 (neg_nonneg.2 (ho.2.1 i)) t.coe_nonneg).2
      rw [hs1, hs1, lw_i₀, neg_zero]
      linarith
  have hmiss : StageMarkov.rpath (lw u L) t b ∉
      Hit (gapR a.realDriver t) Δ ∪ Hit (-gapL a.realDriver t) Δ := fun h =>
    hret ⟨htl, hSG, by rw [hs1', hs2']; exact h⟩
  have hBb := no_return hal ha.gen ha.frozen.1 ha.zero hb.gen hb.frozen.1 hb.zero hst htl (hre htl)
    hab hR0 hN1 hBa hN3 hN4 hΔ hmiss
  refine ⟨htl, hab, fun r hr => ⟨hBa r (hst.trans hr), hBb r hr⟩, fun hl => ?_⟩
  have he : b.path.finish = b.endPoint := N6_3Fin.path_finish_eq hb.gen
  have he' : b.endPoint = pt (b.η b.life.toNNReal) := ite_eq_right hl.ne
  obtain ⟨z, hz, hbad⟩ := hfin (by rw [he, he']; exact OnePoint.coe_ne_infty _)
  have hze : z = b.η b.life.toNNReal := N9_2Path.pt_injective (by rw [← hz, he, he'])
  have htT : t ≤ b.life.toNNReal := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hl.ne]; exact htl.le
  obtain ⟨x, hx, hxe⟩ := finish_left hu hL0 hR0 hmk (fun m hm => (hmk .left m hm).trans_le hRL) htot
    hbad (by rw [hze]; exact hBb _ htT)
  exact ⟨x, hx, by rw [← he, hz, hxe]⟩

end IGBlueprint.Lib.N8_3Fin
