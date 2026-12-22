import IGBlueprint.Lib.N31_7FinPair
import IGBlueprint.Lib.N31_7FinWind

/-!
# Node 31.7: finitely many opposite rays separate

`sep_pair`: let the ray from `a` pass a point `p` far away which the ray from `b` does not reach. Two seeds on both sides of the
first ray near `p` have opposite rays such that no connected set in the smaller disc which avoids them contains both a seed joined
to `a` and a seed joined to `b`: the closed walk through the two seeds winds once about the first and not about the second.
`sepStep`: a finite net gives `SepStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.WindSwap (WindsP)

variable {E : ℂ → PlaneRay} {M : ℂ → ℝ → ℂ}

theorem arm_same (W : Wld E M) {u v : ℂ} (hu : u ∈ dy) (hv : v ∈ dy) (huv : u ≠ v) : Arm (E v) v (pos (E u) u) u :=
  arm_of_cr (W.hub v hv).nice ((W.hub u hu).nice.ridge u) (W.off u hu v hv huv) huv (W.off v hv u hu huv.symm)
    (W.cr v hv u hu)

/-- **The walk about a hub with known ports.** -/
theorem walk_about (W : Wld E M) {u u' v : ℂ} (hu : u ∈ dy) (hu' : u' ∈ dy) (hv : v ∈ dy) (huu : u ≠ u') (huv : u ≠ v)
    (huv' : u' ≠ v) {i j : Fin 2} (hi : Attached (E v) v 0 (crv (pos (E u) u) u) i)
    (hj : Attached (E v) v 0 (crv (pos (E u') u') u') j) :
    WindsP (((crv (pos (E u) u) u).joinPath (crv (pos (E u') u') u')).join ((crv (M u') u').joinPath (crv (M u) u))) v
      ((i.val : ℤ) - (j.val : ℤ)) := by
  have h1 := path_ends ((W.hub u hu).nice.ridge u) ((W.hub u' hu').nice.ridge u') huu (W.off u hu u' hu' huu)
    (W.off u' hu' u hu huu.symm) (W.mrg u hu u' hu')
  have h2 := path_ends (W.ridge u' hu') (W.ridge u hu) huu.symm (W.off' u' hu' u hu huu.symm) (W.off' u hu u' hu' huu)
    (W.mrg' u' hu' u hu)
  exact walk_winds gapOnce stripLift tailIndex tailShift freeTail (W.hub v hv) huu (arm_same W hu hv huv)
    (arm_same W hu' hv huv') (W.arm u hu v hv huv).1 (W.arm u' hu' v hv huv').1 (W.arm u' hu' v hv huv').2 h1.1 h2.1 hi hj

/-- The trace of the walk. -/
theorem walk_trace (W : Wld E M) {u u' : ℂ} (hu : u ∈ dy) (hu' : u' ∈ dy) (huu : u ≠ u') {N : Set ℂ} (hN : u ∈ N) (hN' : u' ∈ N)
    (hj : Joined (pos (E u) u) (pos (E u') u') N) :
    (((crv (pos (E u) u) u).joinPath (crv (pos (E u') u') u')).join ((crv (M u') u').joinPath (crv (M u) u))).finiteTrace ⊆
      N ∪ (tr (M u') u' ∪ tr (M u) u) := by
  obtain ⟨-, -, a1, -, a2⟩ := path_ends ((W.hub u hu).nice.ridge u) ((W.hub u' hu').nice.ridge u') huu (W.off u hu u' hu' huu)
    (W.off u' hu' u hu huu.symm) (W.mrg u hu u' hu')
  obtain ⟨-, b1, -, b2, -⟩ := path_ends (W.ridge u' hu') (W.ridge u hu) huu.symm (W.off' u' hu' u hu huu.symm)
    (W.off' u hu u' hu' huu) (W.mrg' u' hu' u hu)
  unfold Curve.finiteTrace
  rw [N7_3Fin.trace_join (a1.trans b1.symm), preimage_union]
  exact union_subset_union (a2 N hN hN' hj) b2

/-- **One far point separates two classes of seeds.** -/
theorem sep_pair (W : Wld E M) {a b o : ℂ} {s : ℝ} (hs : 0 < s) (ha : a ∈ dy) (hb : b ∈ dy) {t : ℝ}
    (hsim : Sim (pos (E a) a) t) (hout : pos (E a) a t ∉ closedBall o (3 / 2 * s)) (hoff : pos (E a) a t ∉ tr (pos (E b) b) b) :
    ∃ u ∈ dy, ∃ u' ∈ dy, u ∉ closedBall o s ∧ u' ∉ closedBall o s ∧
      ∀ z ∈ dy ∩ ball o s, ∀ z' ∈ dy ∩ ball o s, Joined (pos (E z) z) (pos (E a) a) (ball o (3 / 2 * s)) →
        Joined (pos (E z') z') (pos (E b) b) (ball o (3 / 2 * s)) → ∀ A, IsPreconnected A → A ⊆ ball o s →
          Disjoint A (tr (M u) u) → Disjoint A (tr (M u') u') → z ∈ A → z' ∈ A → False := by
  have Ha := W.hub a ha
  have Hb := W.hub b hb
  have hra := Ha.nice.ridge a
  set p := pos (E a) a t with hp
  obtain ⟨f, hf⟩ := exists_flat (hra.arc t)
  have hO : ball p (s / 2) ∩ (closedBall o (3 / 2 * s))ᶜ ∩ (tr (pos (E b) b) b)ᶜ ∈ 𝓝 p :=
    inter_mem (inter_mem (ball_mem_nhds _ (by positivity)) (isClosed_closedBall.isOpen_compl.mem_nhds hout))
      ((tr_closed (Hb.nice.ridge b)).isOpen_compl.mem_nhds hoff)
  obtain ⟨N, hN, hNO⟩ := exists_nb hsim hf hO
  have hN1 : N ⊆ ball p (s / 2) := fun w hw => (hNO hw).1.1
  have hN2 : ∀ w ∈ N, w ∉ closedBall o (3 / 2 * s) := fun w hw => (hNO hw).1.2
  have hN3 : ∀ w ∈ N, w ∉ tr (pos (E b) b) b := fun w hw => (hNO hw).2
  have hN4 : ∀ w ∈ N, w ∉ closedBall o s := fun w hw h => hN2 w hw (closedBall_subset_closedBall (by linarith) h)
  have hdist : ∀ z ∈ ball o s, s / 2 ≤ dist p z := fun z hz => by
    have h1 : 3 / 2 * s < dist p o := not_le.1 fun h => hout h
    have h2 := dist_triangle p z o
    have h3 : dist z o < s := hz
    linarith
  obtain ⟨u, hu, huN, hus, su, tu, mu, nu⟩ := W.fork a ha t hsim f hf N (hN.opn.mem_nhds hN.mem) .right
  obtain ⟨u', hu', huN', hus', su', tu', mu', nu'⟩ := W.fork a ha t hsim f hf N (hN.opn.mem_nhds hN.mem) .left
  have huu : u ≠ u' := by
    rintro rfl
    simp only [Side.sign] at hus hus'
    linarith
  have hru := (W.hub u hu).nice.ridge u
  have hru' := (W.hub u' hu').nice.ridge u'
  have hJ : Joined (pos (E u) u) (pos (E u') u') N := joined_of_fork hN hru ⟨su, tu, mu, nu⟩ ⟨su', tu', mu', nu'⟩ hru'
  refine ⟨u, hu, u', hu', hN4 u huN, hN4 u' huN', ?_⟩
  intro z hz z' hz' hza hzb A hA hAs hd hd' hzA hzA'
  have hne : ∀ {w : ℂ}, w ∈ ball o s → u ≠ w ∧ u' ≠ w := fun hw =>
    ⟨fun h => hN4 u huN (h ▸ ball_subset_closedBall hw), fun h => hN4 u' huN' (h ▸ ball_subset_closedBall hw)⟩
  have hAoff : Disjoint A (((crv (pos (E u) u) u).joinPath (crv (pos (E u') u') u')).join
      ((crv (M u') u').joinPath (crv (M u) u))).finiteTrace := by
    refine Disjoint.mono_right (walk_trace W hu hu' huu huN huN' hJ) (disjoint_union_right.2 ⟨?_, disjoint_union_right.2 ⟨hd', hd⟩⟩)
    exact disjoint_left.2 fun w hw hwN => hN4 w hwN (ball_subset_closedBall (hAs hw))
  -- about `z` the ports are different
  have h1 : WindsP (((crv (pos (E u) u) u).joinPath (crv (pos (E u') u') u')).join ((crv (M u') u').joinPath (crv (M u) u))) z
      (-1) := by
    obtain ⟨s₁, t₁, m1, n1, n1'⟩ := hza
    have ht : t₁ < t := by
      by_contra hcon
      exact hout (ball_subset_closedBall (n1' t (not_lt.1 hcon)))
    obtain ⟨σ, hNz, hσ⟩ := hN.of_mat m1 ht fun r hr h => hN2 _ h (ball_subset_closedBall (n1 r hr))
    have hfk : ∀ {x : ℝ → ℂ} {s₂ t₂ : ℝ}, Mat (pos (E a) a) x s₂ t₂ → (∀ r ≤ t₂, x r ∈ N) →
        ∃ s' t', Mat (pos (E z) z) x s' t' ∧ ∀ r ≤ t', x r ∈ N := fun {x s₂ t₂} m2 n2 => by
      have h3 : t₁ ≤ s₂ := by
        by_contra hcon
        refine hN2 _ (n2 t₂ le_rfl) ?_
        rw [← m2.pos]
        exact ball_subset_closedBall (n1' s₂ (not_le.1 hcon).le)
      obtain ⟨s₃, -, m3, -⟩ := m1.symm.later h3
      exact ⟨s₃, t₂, m3.symm.trans m2, n2⟩
    obtain ⟨i1, i2⟩ := opp_ports (W.hub z hz.1) hNz (by rw [hσ]; exact hN1.trans (ball_subset_ball (hdist z hz.2)))
      (arm_same W hu hz.1 (hne hz.2).1) (arm_same W hu' hz.1 (hne hz.2).2) ⟨huN, hus⟩ ⟨huN', hus'⟩ (hfk mu nu) (hfk mu' nu')
    simpa using walk_about W hu hu' hz.1 huu (hne hz.2).1 (hne hz.2).2 i1 i2
  -- about `z'` they are equal
  have h2 : WindsP (((crv (pos (E u) u) u).joinPath (crv (pos (E u') u') u')).join ((crv (M u') u').joinPath (crv (M u) u))) z'
      0 := by
    obtain ⟨s₁, t₁, m1, n1, -⟩ := hzb
    have hoffz : ∀ r, pos (E z') z' r ∉ N := fun r hr => by
      rcases le_total r s₁ with h | h
      · exact hN2 _ hr (ball_subset_closedBall (n1 r h))
      · obtain ⟨r', -, m2, -⟩ := m1.later h
        exact hN3 _ hr (Or.inr ⟨r', m2.pos.symm⟩)
    have hA1 := arm_same W hu hz'.1 (hne hz'.2).1
    have hA2 := arm_same W hu' hz'.1 (hne hz'.2).2
    obtain ⟨i, hi, -⟩ := attach_unique (c := 0) gapOnce stripLift follow tailIndex (W.hub z' hz'.1) hA1 (W.mrg u hu z' hz'.1)
    obtain ⟨j, hj, -⟩ := attach_unique (c := 0) gapOnce stripLift follow tailIndex (W.hub z' hz'.1) hA2 (W.mrg u' hu' z' hz'.1)
    have hij := same_port (W.hub z' hz'.1) hN.opn hN.conn hN.mem (hN1.trans (ball_subset_ball (hdist z' hz'.2))) hoffz hA1 hA2
      huN huN' hJ hi hj
    subst hij
    have h3 := walk_about W hu hu' hz'.1 huu (hne hz'.2).1 (hne hz'.2).2 hi hj
    rwa [sub_self] at h3
  exact absurd (winds_const hA hAoff hzA hzA' h1 h2) (by norm_num)

/-- **Step 3: finitely many opposite rays separate.** -/
theorem sepStep : SepStep := by
  classical
  intro E M W o s hs
  obtain ⟨J, hJf, hJ, hnet⟩ := W.nets o s hs
  -- the two seeds of a pair of the net
  let Q : ℂ → ℂ → ℂ × ℂ → Prop := fun a b u => u.1 ∈ dy ∧ u.2 ∈ dy ∧ u.1 ∉ closedBall o s ∧ u.2 ∉ closedBall o s ∧
    ∀ z ∈ dy ∩ ball o s, ∀ z' ∈ dy ∩ ball o s, Joined (pos (E z) z) (pos (E a) a) (ball o (3 / 2 * s)) →
      Joined (pos (E z') z') (pos (E b) b) (ball o (3 / 2 * s)) → ∀ A, IsPreconnected A → A ⊆ ball o s →
        Disjoint A (tr (M u.1) u.1) → Disjoint A (tr (M u.2) u.2) → z ∈ A → z' ∈ A → False
  let g : ℂ × ℂ → Set ℂ := fun ab => if h : ∃ u, Q ab.1 ab.2 u then {h.choose.1, h.choose.2} else ∅
  have hg : ∀ ab, ∀ u ∈ g ab, u ∈ dy ∧ u ∉ closedBall o s := fun ab u hu => by
    simp only [g] at hu
    split_ifs at hu with h
    · obtain ⟨h1, h2, h3, h4, -⟩ := h.choose_spec
      rcases hu with rfl | rfl
      · exact ⟨h1, h3⟩
      · exact ⟨h2, h4⟩
    · exact hu.elim
  have hgf : ∀ ab, (g ab).Finite := fun ab => by
    simp only [g]
    split_ifs
    · exact (finite_singleton _).insert _
    · exact finite_empty
  refine ⟨⋃ ab ∈ J ×ˢ J, g ab, ?_, (hJf.prod hJf).biUnion fun ab _ => hgf ab, ?_, ?_⟩
  · exact iUnion₂_subset fun ab _ u hu => (hg ab u hu).1
  · exact disjoint_left.2 fun u hu => by
      obtain ⟨ab, -, h⟩ := mem_iUnion₂.1 hu
      exact (hg ab u h).2
  intro A hA hAs hZ z hz z' hz'
  obtain ⟨i, hi, hzi⟩ := hnet z ⟨hz.1, hAs hz.2⟩
  obtain ⟨j, hj, hzj⟩ := hnet z' ⟨hz'.1, hAs hz'.2⟩
  have hR : (3 / 2 * s : ℝ) ≤ 16 / 5 * s := by linarith
  refine ⟨i, hJ hi, j, hJ hj, meets_of_joined hzi hR, ?_, meets_of_joined (joined_symm hzj) hR⟩
  by_contra hcon
  have key : ∀ a ∈ J, ∀ b ∈ J, ∀ {y y' : ℂ}, y ∈ dy ∩ A → y' ∈ dy ∩ A → Joined (pos (E y) y) (pos (E a) a) (ball o (3 / 2 * s)) →
      Joined (pos (E y') y') (pos (E b) b) (ball o (3 / 2 * s)) →
      ¬ ∃ t, Sim (pos (E a) a) t ∧ pos (E a) a t ∉ closedBall o (3 / 2 * s) ∧ pos (E a) a t ∉ tr (pos (E b) b) b := by
    rintro a ha b hb y y' hy hy' h1 h2 ⟨t, h3, h4, h5⟩
    obtain ⟨u, hu, u', hu', h6, h7, h8⟩ := sep_pair W hs (hJ ha).1 (hJ hb).1 h3 h4 h5
    have hex : ∃ u, Q a b u := ⟨(u, u'), hu, hu', h6, h7, h8⟩
    have hge : g (a, b) = {hex.choose.1, hex.choose.2} := dite_eq_left hex
    have hsub : ∀ w ∈ g (a, b), Disjoint A (tr (M w) w) := fun w hw =>
      hZ w (mem_iUnion₂.2 ⟨(a, b), ⟨ha, hb⟩, hw⟩)
    rw [hge] at hsub
    exact hex.choose_spec.2.2.2.2 y ⟨hy.1, hAs hy.2⟩ y' ⟨hy'.1, hAs hy'.2⟩ h1 h2 A hA hAs (hsub _ (mem_insert _ _))
      (hsub _ (mem_insert_of_mem _ rfl)) hy.2 hy'.2
  rcases pick W (hJ hi).1 (hJ hj).1 (hJ hi).2 (hJ hj).2 (show 3 / 2 * s < 16 / 5 * s by linarith) hcon with h | h
  · exact key i hi j hj hz hz' hzi hzj h
  · exact key j hj i hi hz' hz hzj hzi h

end IGBlueprint.Lib.N31_7Fin
