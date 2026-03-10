Section ClassicalLogic.
  Hypothesis Stab : forall (A : Prop), ~~A -> A.
  Variable A B : Prop.
  Theorem DeMorgan1 : ~(A /\ B) <-> ~A \/ ~B.
    split.
      intro u1.
      apply Stab.
      intro u2.
      apply u2.
      left.
      intro a.
      apply u2.
      right.
      intro b.
      apply u1.
      split.
        apply a.
        apply b.
      
      intro v1.
      intro v2.
      elim v1.
        intro na.
        apply na.
        apply v2.
        
        intro nb.
        apply nb.
        apply v2.
    Qed.
    
    Variable p : Set -> Prop.
    
    Theorem DeMorgan3: ~(forall (x : Set), p x) <-> exists (x : Set), ~p x.
      split.
        intro l1.
        apply Stab.
        intro l2.
        apply l1.
        intro x.
        apply Stab.
        intro la.
        apply l2.
        exists x.
        apply la.
        
        intro r1.
        intro r2.
        elim r1.
        intros t pt.
        apply pt.
        apply r2 with (x := t).
        
      Qed.

End ClassicalLogic.




Section MinimalLogic.
  Variable A B : Prop.
  
  Theorem DeMorgan2 : ~(A \/ B) <-> ~A /\ ~B.
    split.
      intro u.
      split.
        intro a.
        apply u.
        left.
        apply a.
        
        intro b.
        apply u.
        right.
        apply b.
    
      intro u. 
      intro v.
      elim v.
        apply u.
      
        apply u.
  Qed.

  Variable p : Set -> Prop.
  
  Theorem DeMorgan4 : ~(exists (x : Set), p x) <-> forall (x : Set), ~ p x.
    split.
      intro l1.
      intro x.
      intro la.
      apply l1.
      exists x.
      apply la.
      
      intro r1.
      intro r2.
      elim r2.
      intros t pt.
      apply r1 with (x := t).
      apply pt.
      
  Qed.
      
    
End MinimalLogic.