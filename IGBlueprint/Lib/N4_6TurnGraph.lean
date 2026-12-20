import IGBlueprint.Lib.N4_6Receiving

/-! A reference launch with a constant integer-turn lift supplies the
receiving graph for every matching valid launch. Integer turns form a
countable set, so the same graph can be used at both matched stopped charts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex

namespace IGBlueprint.Lib.N4_6TurnGraph

open IGBlueprint IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6Receiving

/-- Identity embedding carrying the prescribed continuous argument branch. -/
def turnLaunch (w : Word) (n : ℤ) : Launch := ⟨w,id,fun _ => (n : ℝ)*(2*Real.pi)⟩

theorem turn_arg (n : ℤ) : ArgOf ((n : ℝ)*(2*Real.pi)) 1 := by
  refine ⟨one_ne_zero,?_⟩
  rw [norm_one,ofReal_one,one_mul]
  symm
  unfold cis
  rw [show (((n : ℝ)*(2*Real.pi) : ℝ) : ℂ)*I = (n : ℂ)*(2*Real.pi*I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

theorem turnLaunch_valid {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready) (n : ℤ) :
    (turnLaunch w n).valid N := by
  obtain ⟨hready,hstart,hc,hi,hm,hpole,hd,-,hmono,hreal⟩ := idLaunch_valid hN hw
  exact ⟨hready,hstart,hc,hi,hm,hpole,hd,⟨continuousOn_const,fun z _ => by
    change ArgOf ((n : ℝ)*(2*Real.pi)) (deriv (fun z : ℂ => z) z)
    simp only [deriv_id'']; exact turn_arg n⟩,hmono,hreal⟩

theorem turnLaunch_matches (N : Nest) (q : ℝ) (w : Word) (n : ℤ) :
    (turnLaunch w n).matchesOn N q (turnLaunch w n) :=
  fun _ _ => ⟨Iff.rfl,⟨(n : ℝ)*(2*Real.pi),tendsto_const_nhds,tendsto_const_nhds⟩,fun _ => rfl⟩

/-- The graph at the fixed integer-turn reference launch is valid for every
other matching receiving launch. -/
theorem exists_turn_graph {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) {N : Nest} (hN : N.valid)
    {w : Word} (hw : w.ready) (n : ℤ) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      ∀ B : Launch, B.valid N → (turnLaunch w n).matchesOn N k B →
        ∀ᵐ z ∂paired k B.word, G (B.localField N k z.2) = B.segment N z.1 :=
  reference_graph hk h41 hN (turnLaunch_valid hN hw n) (turnLaunch_matches N k w n)

end IGBlueprint.Lib.N4_6TurnGraph
