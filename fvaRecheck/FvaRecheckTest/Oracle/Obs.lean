namespace FvaRecheckTest.Oracle

inductive End where
  | exited (n : Nat)
  | timedOut
  | setup (msg : String)
  | protocol (msg : String)

structure Obs where
  «end» : End
  out : ByteArray
  err : ByteArray
  outComplete : Bool := true
  errComplete : Bool := true

inductive Expect where
  | infra
  | ioError
  | status (word : String) (detail : String)
  deriving BEq, Repr

structure Vector where
  tool : String
  kernel : String
  name : String
  obs : Obs

end FvaRecheckTest.Oracle
