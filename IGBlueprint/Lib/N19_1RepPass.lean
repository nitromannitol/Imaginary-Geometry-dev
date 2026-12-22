import IGBlueprint.Lib.N19_1RepCells

/-!
# Node 19.1, repaired: the traversal of the chambers

`Fit A p q`: the past `p` runs through the gaps of the arc `A` and the future `q` through its last domain.
`Fit.passes`: the image of the whole path traverses the listed chambers in the listed order, and the visit of the root
of the arc separates the past from the future.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N17_1Fin (Once Meet)
open IGBlueprint.Lib.N17_3Fin (Laid Clocked clocked_fun times2 times2_left times2_right laid_join laid_of first_left
  first_right front_order after_left after_right map_fun marked_ne homeo_run)

local notation "I" => unitInterval

/-- The past and the future of a path over an arc. -/
structure Fit (A p q : Curve) : Prop where
  geo : Geo A p
  meet : Meet p q
  gap : realPt (-1) ∉ p.trace
  stop : Once q (realPt (-1))
  inn : q.trace ⊆ closure (dom A)
  rim : frontier (dom A) ⊆ q.trace
  mark : (fc A).marked

variable {A p q : Curve}

theorem i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

theorem Fit.join (h : Fit A p q) : p.finish = q.start := h.meet.finish.trans h.meet.start.symm

theorem Fit.first0 (h : Fit A p q) : q.firstTime {pt 0} = 0 := by
  have := (N15_4Fin.ft_mem {pt 0} q).1
  exact le_antisymm (N16_1Fin.firstTime_le i0 h.meet.start) this

theorem Fit.first1 (h : Fit A p q) : q.firstTime {realPt (-1)} = 1 := by
  have h1 := N17_2Step.firstTime_spec (c := q) (z := realPt (-1)) ⟨1, i1, h.meet.last⟩
  exact h.stop _ h1.1 h1.2

theorem Fit.past1 (h : Fit A p q) : p.firstTime {pt 0} = 1 := by
  have h1 := N17_2Step.firstTime_spec (c := p) (z := pt 0) ⟨1, i1, h.meet.finish⟩
  exact h.meet.once _ h1.1 h1.2

theorem Fit.within (h : Fit A p q) : (p.join q).trace ⊆ closure half := by
  rw [N7_3Fin.trace_join h.join]; exact union_subset h.meet.inP h.meet.inQ

/-- The first visits of the image of a curve. -/
theorem first_homeo {c : Curve} (S : Sph ≃ₜ Sph) {ψ : ℝ → ℝ} (hψ : Clocked (c.map S) (S ∘ c.run) ψ) {x : Sph}
    (hx : x ∈ c.trace) : (c.map S).firstTime {S x} = ψ (c.firstTime {x}) := by
  obtain ⟨k1, k2⟩ := N17_2Step.firstTime_spec hx
  exact hψ.first k1 (congrArg S k2) fun u hu he => N16_1Fin.firstTime_le hu (S.injective he)

/-- **The traversal of the listed chambers.** -/
theorem Fit.passes (h : Fit A p q) (S : Sph ≃ₜ Sph) :
    Laid ((p.join q).map S).run {n | Act A n} (fun n => (cel A n).image S)
      (fun n => ((cel A n).image S).first ((p.join q).map S)) (fun n => ((cel A n).image S).last ((p.join q).map S)) ∧
    (∀ n, Act A n → ∀ m, Act A m → n ≠ m →
      (((cel A n).image S).last ((p.join q).map S) ≤ ((cel A m).image S).first ((p.join q).map S) ↔ Ear A n m)) ∧
    ∀ n, Act A n → (¬ Ft A n → ((cel A n).image S).last ((p.join q).map S) ≤ ((p.join q).map S).firstTime {S (pt 0)}) ∧
      (Ft A n → ((p.join q).map S).firstTime {S (pt 0)} ≤ ((cel A n).image S).first ((p.join q).map S)) := by
  have g := h.geo
  have hab := h.join
  have hp := g.order
  obtain ⟨φ, hφ⟩ := clocked_fun (WindSwap.continuous_gj hab).continuousOn
  change Clocked (p.join q) (N17_3Fin.after p.run q.run) φ at hφ
  obtain ⟨ψ, hψ⟩ := clocked_fun (homeo_run (c := p.join q) S)
  rw [← map_fun (p.join q) S] at hψ
  set N₁ := {n | Act A n ∧ ¬ Ft A n} with hN₁
  set N₂ := {n | Act A n ∧ Ft A n} with hN₂
  have hN : {n | Act A n} = N₁ ∪ N₂ := by
    ext n; by_cases hn : Ft A n <;> simp [hN₁, hN₂, hn]
  have l1 : Laid p.run N₁ (cel A) (fun n => (cel A n).first p) fun n => (cel A n).last p :=
    laid_of hp.2.2.2.2.2.2.2.1 (fun n hn m hm he => cel_inj hn.1 hm.1 he) (fun n hn => (nft_iff g hn.1).1 hn.2)
      fun C hC => by
        obtain ⟨n, hn, he⟩ := exists_cel g (Or.inr hC)
        exact ⟨n, ⟨hn, (nft_iff g hn).2 (he ▸ hC)⟩, he⟩
  have hfc : ∀ n ∈ N₂, cel A n = fc A := fun n hn => (ft_iff g hn.1).1 hn.2
  have l2 : Laid q.run N₂ (cel A) (fun _ => 0) fun _ => 1 := by
    have htr : q.run '' Icc 0 1 = q.trace := rfl
    refine ⟨⟨fun _ _ => ⟨le_rfl, zero_lt_one, le_rfl⟩, fun n hn m hm hne => ?_, fun a b ha hab hb => ?_⟩,
      fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
    · exact absurd (cel_inj hn.1 hm.1 ((hfc n hn).trans (hfc m hm).symm)) hne
    · obtain ⟨n, hn, he⟩ := exists_cel g (Or.inl rfl : fc A ∈ cells A)
      obtain ⟨x, hx, hx'⟩ := exists_between hab
      exact ⟨n, ⟨hn, (ft_iff g hn).2 he⟩, x, ⟨hx, hx'⟩, ha.trans_lt hx, hx'.trans_le hb⟩
    · rw [hfc n hn]; exact h.meet.start
    · rw [hfc n hn]; exact h.meet.last
    · rw [hfc n hn, htr]; exact h.inn
    · rw [hfc n hn, htr]; exact h.rim
    · rw [hfc n hn]; exact marked_ne h.mark
  have l5 := laid_join (show p.run 1 = q.run 0 from hab) l1 l2 fun n hn hn' => hn'.2 hn.2
  have l6 := l5.clock hφ
  have l7 := (l6.move S).clock hψ
  -- the first visits
  have hsub : p.trace ⊆ (p.join q).trace ∧ q.trace ⊆ (p.join q).trace := by
    rw [N7_3Fin.trace_join hab]; exact ⟨subset_union_left, subset_union_right⟩
  have hgp : ∀ n ∈ N₁, cel A n ∈ gaps A := fun n hn => (nft_iff g hn.1).1 hn.2
  have m0 : pt 0 ∈ q.trace := ⟨0, i0, h.meet.start⟩
  have m1 : realPt (-1) ∈ q.trace := ⟨1, i1, h.meet.last⟩
  have o1 : Once p (realPt (-1)) := fun t _ he => absurd (he ▸ N9_8.run_mem_trace p t) h.gap
  have t1 : ∀ n ∈ N₁ ∪ N₂, ψ (φ (times2 N₁ (fun n => (cel A n).first p) (fun _ => 0) n)) =
      ((cel A n).image S).first ((p.join q).map S) := by
    rintro n (hn | hn)
    · have hc := (hp.2.2.2.2.2.2.2.1.1 _ (hgp n hn)).2.1
      rw [times2_left hn]
      show _ = ((p.join q).map S).firstTime {S (cel A n).enter}
      rw [first_homeo S hψ (hsub.1 hc), first_left hφ hc]; rfl
    · rw [times2_right fun h => h.2 hn.2, hfc n hn]
      show _ = ((p.join q).map S).firstTime {S (pt 0)}
      rw [first_homeo S hψ (hsub.2 m0), first_right hφ hab m0 h.meet.once, h.first0]
  have t2 : ∀ n ∈ N₁ ∪ N₂, ψ (φ (times2 N₁ (fun n => (cel A n).last p) (fun _ => 1) n)) =
      ((cel A n).image S).last ((p.join q).map S) := by
    rintro n (hn | hn)
    · have hc := (hp.2.2.2.2.2.2.2.1.1 _ (hgp n hn)).2.2.1
      rw [times2_left hn]
      show _ = ((p.join q).map S).firstTime {S (cel A n).leave}
      rw [first_homeo S hψ (hsub.1 hc), first_left hφ hc]; rfl
    · rw [times2_right fun h => h.2 hn.2, hfc n hn]
      show _ = ((p.join q).map S).firstTime {S (realPt (-1))}
      rw [first_homeo S hψ (hsub.2 m1), first_right hφ hab m1 o1, h.first1]
  have hhalf : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hcut : ((p.join q).map S).firstTime {S (pt 0)} = ψ (φ (1 / 2)) := by
    rw [first_homeo S hψ (hsub.2 m0), first_right hφ hab m0 h.meet.once, h.first0]; norm_num
  have l8 := l7.congr (fun _ _ => rfl) t1 t2
  rw [hN]
  refine ⟨l8, fun n hn m hm hnm => ?_, fun n hn => ⟨fun hF => ?_, fun hF => ?_⟩⟩
  · have hn' : n ∈ N₁ ∪ N₂ := hN ▸ hn
    have hm' : m ∈ N₁ ∪ N₂ := hN ▸ hm
    rw [← t2 n hn', ← t1 m hm', ear_iff g hn hm]
    refine ((l6.move S).clock_order hψ hn' hm' hnm).trans ((l5.clock_order hφ hn' hm' hnm).trans ?_)
    rcases hn' with hn' | hn' <;> rcases hm' with hm' | hm'
    · have h1 := hgp n hn'
      have h2 := hgp m hm'
      rw [times2_left hn', times2_left hm', ← front_order hp h1 h2 fun e => hnm (cel_inj hn hm e)]
      constructor
      · intro h3; exact Or.inr ⟨h1, h2, by linarith⟩
      · rintro (⟨-, h3⟩ | ⟨-, -, h3⟩)
        · exact absurd (h3 ▸ h2) (fc_notMem g)
        · linarith
    · rw [times2_left hn', times2_right fun h => h.2 hm'.2]
      exact iff_of_true (by linarith [(l1.mem_v hn').2]) (Or.inl ⟨hgp n hn', hfc m hm'⟩)
    · rw [times2_right fun h => h.2 hn'.2, times2_left hm']
      refine iff_of_false (by linarith [(l1.mem_u hm').2]) ?_
      rw [hfc n hn']
      rintro (⟨h3, -⟩ | ⟨h3, -⟩) <;> exact fc_notMem g h3
    · exact absurd (cel_inj hn hm ((hfc n hn').trans (hfc m hm').symm)) hnm
  · have hn' : n ∈ N₁ := ⟨hn, hF⟩
    have h1 := l1.mem_v hn'
    rw [← t2 n (Or.inl hn'), hcut, times2_left hn']
    have h2 : (cel A n).last p / 2 ∈ I := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    exact hψ.mono (hφ.maps h2) (hφ.maps hhalf) (hφ.mono h2 hhalf (by linarith [h1.2]))
  · have hn' : n ∈ N₂ := ⟨hn, hF⟩
    rw [← t1 n (Or.inr hn'), hcut, times2_right fun h => h.2 hF, add_zero]

/-- The pieces of the image. -/
theorem Fit.piece_past (h : Fit A p q) (S : Sph ≃ₜ Sph) {C : Chamber} (hC : C ∈ gaps A) :
    (C.image S).piece ((p.join q).map S) = (C.piece p).map S := by
  obtain ⟨-, h1, h2, h3, -⟩ := h.geo.order.2.2.2.2.2.2.2.1.1 C hC
  have hsub : p.trace ⊆ (p.join q).trace := by rw [N7_3Fin.trace_join h.join]; exact subset_union_left
  have h4 : (p.join q).firstTime {C.enter} < (p.join q).firstTime {C.leave} := by
    obtain ⟨φ, hφ⟩ := clocked_fun (WindSwap.continuous_gj h.join).continuousOn
    change Clocked (p.join q) (N17_3Fin.after p.run q.run) φ at hφ
    rw [first_left hφ h1, first_left hφ h2]
    have a1 := N17_2Step.firstTime_spec h1
    have a2 := N17_2Step.firstTime_spec h2
    refine hφ.lt_of ⟨by linarith [a1.1.1], by linarith [a1.1.2]⟩ ⟨by linarith [a2.1.1], by linarith [a2.1.2]⟩
      (by have h3 : p.firstTime {C.enter} < p.firstTime {C.leave} := h3; linarith) ?_
    rw [after_left _ _ a1.1.2, after_left _ _ a2.1.2, a1.2, a2.2]
    exact marked_ne hC.1
  show ((p.join q).map S).between (S C.enter) (S C.leave) = _
  rw [N17_1Fin.between_map h.within S.continuous.continuousOn S.injective.injOn (hsub h1) (hsub h2) h4,
    h.meet.left h1 h2 h3]
  rfl

theorem Fit.piece_future (h : Fit A p q) (S : Sph ≃ₜ Sph) :
    ((fc A).image S).piece ((p.join q).map S) = q.map S := by
  have m0 : pt 0 ∈ q.trace := ⟨0, i0, h.meet.start⟩
  have m1 : realPt (-1) ∈ q.trace := ⟨1, i1, h.meet.last⟩
  have o1 : Once p (realPt (-1)) := fun t _ he => absurd (he ▸ N9_8.run_mem_trace p t) h.gap
  have hsub : q.trace ⊆ (p.join q).trace := by rw [N7_3Fin.trace_join h.join]; exact subset_union_right
  have h3 : q.firstTime {pt 0} < q.firstTime {realPt (-1)} := by rw [h.first0, h.first1]; exact zero_lt_one
  have h4 : (p.join q).firstTime {pt 0} < (p.join q).firstTime {realPt (-1)} := by
    obtain ⟨φ, hφ⟩ := clocked_fun (WindSwap.continuous_gj h.join).continuousOn
    change Clocked (p.join q) (N17_3Fin.after p.run q.run) φ at hφ
    rw [first_right hφ h.join m0 h.meet.once, first_right hφ h.join m1 o1, h.first0, h.first1]
    refine hφ.lt_of ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    rw [after_right h.join le_rfl, after_right h.join zero_le_one, show q.run 0 = pt 0 from h.meet.start,
      show q.run 1 = realPt (-1) from h.meet.last]
    exact marked_ne h.mark
  show ((p.join q).map S).between (S (pt 0)) (S (realPt (-1))) = _
  rw [N17_1Fin.between_map h.within S.continuous.continuousOn S.injective.injOn (hsub m0) (hsub m1) h4,
    h.meet.right m0 m1 h.meet.once o1 h3]
  show (q.part (q.firstTime {pt 0}) (q.firstTime {realPt (-1)})).map S = _
  rw [h.first0, h.first1, StrongMarkov.part_zero_one']

end IGBlueprint.Lib.N19_1Rep
