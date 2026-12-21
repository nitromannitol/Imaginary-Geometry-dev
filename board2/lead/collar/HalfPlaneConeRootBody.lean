theorem n72_10 (K α β : ℝ) (hK : 4 < K) (ha : α < chi (dual K)) :
    let p := halfPlaneCone K α β
    let a := p.circular
    p.c = K-6-2*π*α/lam K ∧
    (p.law.map Prod.fst = radial K (-β/Real.sqrt K) a) ∧
    (∀ x ∈ Ioo (0 : ℝ) π,
      -(a.harmonic K p.C (cis x) + insertion (a.strength K) (-β) (cis x)) =
        -lam K - 3*period (dual K)/4 + chi (dual K)*x) ∧
    radial 8 (-1/Real.sqrt 8) (halfPlaneCone 8 0 1).circular ≠
      radial 8 1 (halfPlaneCone 8 0 1).circular := by
  intro p a
  have hK0 : 0<K := by linarith
  have hpc : p.c=(period (dual K)-2*π*α)/lam K-2 := rfl
  have hac : -2<p.c := by
    rw [hpc,sub_eq_add_neg]
    have hl : 0<lam K := div_pos Real.pi_pos (Real.sqrt_pos.2 hK0)
    have hp : 0<period (dual K)-2*π*α := by
      unfold period
      nlinarith [mul_pos (show 0<2*π by positivity) (sub_pos.2 ha)]
    linarith [div_pos hp hl]
  have hzero (s : Side) : Word.bare.total s=0 := by
    cases s <;> rfl
  have haw : a=CircleWord.one 0 π p.c := by
    change p.circular=_
    unfold ConeProfile.circular
    have hw : p.word=Word.bare := rfl
    have hc : p.closing=π := rfl
    rw [hw,hc,hzero,hzero,sub_zero,sub_zero]
    rfl
  have hlegal : a.legal := haw.symm ▸ Lib.N72_10.one_word_pi_legal hac
  have hker : DiskKernels K (-β) p.C (diskK K (-β) p.C) := Classical.epsilon_spec (n21_1 K (-β) p.C hK0).2
  refine ⟨hpc.trans (Lib.N72_10.half_plane_cone_weight hK0), (hker.2 a hlegal.1).1.1, ?_, ?_⟩
  · intro x hx
    rw [haw]
    exact Lib.N72_10.half_plane_cone_bank hK0 hx
  · let p₈ := halfPlaneCone 8 0 1
    have hc : p₈.c=2 := by
      change (period (dual 8)-2*π*0)/lam 8-2=2
      rw [Lib.N72_10.half_plane_cone_weight (by norm_num : 0<(8:ℝ))]
      norm_num
    have hw : p₈.circular=CircleWord.one 0 π p₈.c := by
      unfold ConeProfile.circular
      have hpw : p₈.word=Word.bare := rfl
      have hpc : p₈.closing=π := rfl
      rw [hpw,hpc,hzero,hzero,sub_zero,sub_zero]
      rfl
    change radial 8 (-1/Real.sqrt 8) p₈.circular≠radial 8 1 p₈.circular
    apply Lib.N72_10.radial_ne_of_drift (by norm_num)
    · rw [hw,hc]
      exact Lib.N72_10.one_word_pi_legal (by norm_num)
    · exact ne_of_lt ((div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num : 0<(8:ℝ)))).trans (by norm_num))
